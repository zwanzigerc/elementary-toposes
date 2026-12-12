"""Record library and audit imports after lake build. Use --check in CI."""
import argparse
import csv
import io
import json
import os
from pathlib import Path
import re
import subprocess

os.chdir(Path(__file__).resolve().parents[1])
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--check", action="store_true", help="Fail if the records differ")
args = parser.parse_args()


def run(*cmd, source=None):
    return subprocess.run(cmd, input=source, capture_output=True, check=True,
                          text=True).stdout.strip()


def save(path, content):
    file = Path("credits") / path
    if args.check:
        if file.read_text() != content:
            raise SystemExit(f"{file} is stale. Run python3 scripts/credits.py after lake build.")
    else:
        file.write_text(content)


def authors(path):
    """Preserve names, including continuation lines, without guessing authorship."""
    head = path.read_text().split("-/", 1)[0]
    match = re.search(r"^[ \t]*(?:Authors?:[ \t]*)+", head, re.M)
    if not match:
        return ""
    # Long lists can wrap without indentation, typically after a comma.
    lines = head[match.end():].splitlines()
    names = lines[0].strip()
    for line in lines[1:]:
        if not line.strip() or not (names.endswith(",") or line[0].isspace()):
            break
        names += " " + line.strip()
    return names


# Include the proof library, tests and Lean metaprogramming used by the audits.
sources = run("git", "ls-files", "*.lean").splitlines()
direct = {}
for file in sources:
    for mod in re.findall(r"^[ \t]*(?:public )?(?:meta )?import\s+([\w.]+)", Path(file).read_text(), re.M):
        if mod.split(".")[0] not in {"ElementaryToposes", "ToposPort"}:
            direct.setdefault(mod, []).append(file)
probe = "\n".join(f"import {mod}" for mod in ["ElementaryToposes", *sorted(direct)])
probe += """
open Lean in
run_cmd do
  for mod in (← getEnv).header.moduleNames do
    IO.println s!"MODULE {mod}"
"""
output = run("lake", "env", "lean", "--stdin", source=probe)
modules = sorted(set(re.findall(r"^MODULE (\S+)", output, re.M)))
if not direct.keys() <= set(modules):
    raise SystemExit("Could not resolve every directly imported module")

packages = json.loads(Path("lake-manifest.json").read_text())["packages"]
version = Path("lean-toolchain").read_text().strip().split(":")[-1]
roots = {"lean4": Path(run("lean", "--print-prefix"))}
repos = {"lean4": ("https://github.com/leanprover/lean4", version)}
for p in packages:
    roots[p["name"]] = Path(".lake/packages") / p["name"]
    repos[p["name"]] = (p["url"].removesuffix(".git"), p["rev"])

owners = {name.lower(): name for name in roots}
owners.update(dict.fromkeys(["init", "lean", "std"], "lean4"))
table = io.StringIO()
writer = csv.writer(table, delimiter="\t", lineterminator="\n")
writer.writerow(["Package", "Source file", "Authors listed in source header"])
counts = dict.fromkeys(roots, 0)
rows = []
for mod in modules:
    ns = mod.split(".")[0]
    if ns in {"ElementaryToposes", "ToposPort"}:
        continue
    package = owners[ns.lower()]
    path = mod.replace(".", "/") + ".lean"
    source = roots[package] / path
    if package == "lean4":
        # Toolchain archives put the repository's src/ tree under src/lean/.
        source = roots[package] / "src/lean" / path
        path = "src/" + path
    names = authors(source)
    counts[package] += 1
    writer.writerow([package, path, names or f"{package} contributors"])
    if mod in direct:
        repo, rev = repos[package]
        clients = ", ".join(f"[`{Path(f).stem}`](../{f})" for f in sorted(direct[mod]))
        rows.append(f"| [`{mod}`]({repo}/blob/{rev}/{path}) | {names or package + ' contributors'} | {clients} |")

doc = """# Imported code

We thank the authors and contributors of Lean, mathlib and the packages below.
The [module index](modules.tsv) credits the authors named in the source headers for
direct and transitive imports of the library, tests and Lean audit scripts. Where a header
omits individual names, we credit the package contributors collectively. Source paths
are relative to the pinned repositories. File headers need not list every contributor.

## Pinned dependencies

The counts refer to modules loaded by Lean. A zero denotes a dependency present in
the [Lake manifest](../lake-manifest.json) but absent from this import graph.

| Project | Revision | License | Modules |
| --- | --- | --- | ---: |
"""
for name, (repo, rev) in repos.items():
    license_text = (roots[name] / "LICENSE").read_text().strip()
    if license_text.startswith("Apache License") and "Version 2.0" in license_text:
        license_name = "Apache 2.0"
    elif license_text.startswith("MIT License"):
        license_name = "MIT"
    else:
        raise ValueError(f"Check license for {name}")
    doc += f"| [{name}]({repo}) | [`{rev[:12]}`]({repo}/tree/{rev}) | [{license_name}]({repo}/blob/{rev}/LICENSE) | {counts[name]} |\n"
doc += """
## Direct imports

| Source at the pinned revision | Authors listed in the header | Imported by |
| --- | --- | --- |
"""
doc += "\n".join(rows)
doc += """

See [source notices](../THIRD_PARTY_NOTICES.md) for code adaptations.
After building, run `python3 scripts/credits.py` to regenerate these records.
"""
save("README.md", doc)
save("modules.tsv", table.getvalue())
print(f"Verified {len(rows)} direct imports and {sum(counts.values())} external modules in total.")
