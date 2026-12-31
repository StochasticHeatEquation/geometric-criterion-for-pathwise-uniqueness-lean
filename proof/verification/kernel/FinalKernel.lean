import Lean.Replay
import Lean.CoreM
open Lean
def main (xs : List String) : IO Unit := do
  let [path] := xs | throw <| IO.userError "pass a target list"
  initSearchPath (← findSysroot)
  let names := ((← IO.FS.readFile path).splitOn "\n").filter (· != "") |>.map (·.toName)
  let wanted : Std.HashSet Name := Std.HashSet.ofList names
  let mut deps : Std.HashSet Name := {}
  let mut batches : Array (Name × Std.HashMap Name ConstantInfo) := #[]
  let mut imports : Array Import := #[]
  let mut skipped := 0
  let mut thms := 0
  let mut declared := 0
  let mut seen : Std.HashSet Name := {}
  for name in names do
    if name == `SHEUnified || name.toString.contains "Joint104" then throw <| IO.userError s!"Forbidden root {name}"
    let obj ← findOLean name
    let mut paths := #[obj]
    let server := OLeanLevel.server.adjustFileName obj
    let priv := OLeanLevel.private.adjustFileName obj
    if ← server.pathExists then paths := paths.push server
    if ← priv.pathExists then paths := paths.push priv
    let data ← readModuleDataParts paths
    let some (body,_) := data.back? | throw <| IO.userError s!"No data in {name}"
    let some (pub,_) := data[0]? | throw <| IO.userError s!"No public data in {name}"
    for imp in pub.imports do
      if wanted.contains imp.module && !seen.contains imp.module then
        throw <| IO.userError s!"Out of order {name} {imp.module}"
      if !wanted.contains imp.module && !deps.contains imp.module then
        imports := imports.push {module := imp.module}
        deps := deps.insert imp.module
    let mut entries : Std.HashMap Name ConstantInfo := {}
    for n in body.constNames, info in body.constants do
      declared := declared + 1
      if info.isUnsafe || info.isPartial then
        IO.println s!"SKIP {name} {n}"
        skipped := skipped + 1
      if let .thmInfo _ := info then thms := thms + 1
      entries := entries.insert n info
    batches := batches.push (name,entries)
    seen := seen.insert name
    IO.println s!"INPUT {name} {body.constNames.size}"
  IO.println s!"Frontier {imports.size}, modules {wanted.size}, entries {declared}, theorem entries {thms}, unsafe or partial {skipped}"
  let env ← importModules imports {}
  for n in env.header.moduleNames do
    if wanted.contains n then throw <| IO.userError s!"Unexpected replay target in initial environment {n}"
  IO.println s!"Base modules {env.header.moduleNames.size}"
  let base := env.toKernelEnv
  let check := [`L18Link19.Delivery.historical_full, `L18Link19.Delivery.historical_matrix, `L18Link19.Delivery.panels_on_projected_record, `L18Link19.Delivery.historical_local, `L18Link19.Delivery.original_dual, `L18Link19.Delivery.original_shape, `Unified.QuantZoom.Historical.at_witness, `Unified.QuantZoom.Historical.paper, `Unified.QuantZoom.Historical.fixed, `Unified.QuantZoom.Historical.quantitative_return_original, `SHEUnified.DC30.Growth20.original, `SHEUnified.DC30.Growth20.original_weak, `SHEUnified.DC30.Growth20.ordered_growth, `SHEUnified.DC30.Growth20.on_witness, `DS5.Success.V8.estimate28, `DS5.Success.V8.white_success28, `DS5.Success.V8.marked_success28, `DS5.RealRows.Front.Actual.detection, `DS5.RealRows.Front.Actual.detection_original, `DS5.RealRows.Front.Actual.white_original, `DS5.RealRows.Front.Actual.marked_original, `SHEUnified.OriginalSeparation.physical_detection_original, `SHEUnified.OriginalSeparation.detection_v8_original, `SHEUnified.OriginalSeparation.separation_original, `SHEUnified.OriginalSeparation.unified_original, `SHEUnified.OriginalSeparation.original_paper, `SHEUnified.OriginalSeparation.theorem_1_2]
  for n in check do
    if (base.find? n).isSome then throw <| IO.userError s!"Pre-existing declaration {n}"
  let mut result := base
  for (moduleName,batch) in batches do
    result ← result.replay batch
    IO.println s!"REPLAY {moduleName} {batch.size}"
  for n in check do
    let some (.thmInfo _) := result.find? n | throw <| IO.userError s!"Missing theorem {n}"
    IO.println s!"KERNEL {n}"
  IO.println s!"Kernel replay passed for {wanted.size} modules"
