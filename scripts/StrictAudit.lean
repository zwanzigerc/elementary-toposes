import ElementaryToposes
import Lean

set_option maxHeartbeats 0
set_option maxRecDepth 10000
open Lean in
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  let mut modules : Nat := 0
  let mut used : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless [`ElementaryToposes].any (fun k => k.isPrefixOf mod) do continue
    modules := modules + 1
    logInfo m!"{mod} has {data.constNames.size} declarations"
    for name in data.constNames do
      count := count + 1
      for axName in ← collectAxioms name do
        unless #[`propext, `Classical.choice, `Quot.sound].contains axName do
          throwError "{name} depends on {axName}"
        used := used.insert axName
  unless count == 345 && modules == 20 do
    throwError "Unexpected coverage of the frozen library: {count} declarations in {modules} modules"
  logInfo m!"Checked {count} declarations in {modules} modules using {used.toList}"
