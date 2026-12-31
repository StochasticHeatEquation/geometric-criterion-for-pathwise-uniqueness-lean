import SHEOriginal
import Lean.Util.CollectAxioms
open Lean
set_option maxHeartbeats 300000000 in
#eval show CoreM Unit from do
  let env ← getEnv
  let files ← IO.FS.readFile "production-modules.txt"
  let modules := (files.splitOn "\n").filter (· != "")
  let keep : Std.HashSet String := .ofList modules
  let mut count : Nat := 0
  let mut owners : Std.HashMap Name Name := {}
  for i in [:env.header.moduleNames.size] do
    let owner := env.header.moduleNames[i]!
    if keep.contains owner.toString then
      let m := env.header.moduleData[i]!
      let mut empty : Nat := 0
      for nm in m.constNames do
        if let some other := owners[nm]? then
          IO.println s!"DUPLICATE {nm} {other} {owner}"
        owners := owners.insert nm owner
        let xs ← collectAxioms nm
        if xs.isEmpty then empty := empty + 1
        for ax in xs do
          if ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound then
            throwError "unapproved axiom {ax} at {owner} {nm}"
      IO.println s!"V23MOD {owner} {m.constNames.size} {empty}"
      count := count + 1
  if count != keep.size then throwError "missing modules, have {count} of {keep.size}"
  IO.println s!"V23PASS {count} {owners.size}"

