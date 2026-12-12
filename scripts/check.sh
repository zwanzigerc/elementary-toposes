#!/usr/bin/env bash
# Run from any directory. Pass --cache on a fresh checkout to download mathlib artifacts.
set -euo pipefail
cd "$(dirname "$0")/.."
export MATHLIB_NO_CACHE_ON_UPDATE=1

if [[ ${1:-} == --cache ]]; then
  # Resolve the manifest before reading imports from dependency checkouts.
  lake env true
  # The cache tool follows transitive imports inside mathlib. Supply every
  # directly imported mathlib module, including those used only by tests.
  imports=$(
    find . -name .lake -prune -o -name '*.lean' -type f -exec \
      awk '$1 == "public" { $1 = $2; $2 = $3 }
           $1 == "import" && $2 ~ /^Mathlib(\.|$)/ { print $2 }' {} + | sort -u
  )
  [[ -n "$imports" ]]
  # Lean module names are whitespace-free.
  printf '%s\n' "$imports" | xargs lake exe cache get
fi

lake build
for test in scripts/{ElementaryAssumptions,ClientImports,AxiomCheck,StrictAudit,CheckPackage}.lean; do
  lake env lean "$test"
done
lake env leanchecker --verbose ElementaryToposes ToposPort
