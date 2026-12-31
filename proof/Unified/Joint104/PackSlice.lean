import Unified.Joint104.Parallel

namespace Joint104.Literal.Block
open Lean Elab Term

/-- Compact witness for the 247 signed target values. All 247 lanes are
independently matched to the archived panel in matchesAt and match_sound. -/
elab "packColumn%" a:num b:num : term => do
  let mut t := (a.getNat <<< 7904) + b.getNat
  let mut z := 0
  for j in [0:247] do
    z := z + ((t % (2^64)) <<< (512*j))
    t := t >>> 64
  unless t == 0 do throwError "target overflow"
  return mkRawNatLit z
end Joint104.Literal.Block
