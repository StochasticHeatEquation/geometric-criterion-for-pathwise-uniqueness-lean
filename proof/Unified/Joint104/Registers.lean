import Lean
import Unified.Joint104.ReduceInput

-- Upstream/ReductionRegisters
namespace Joint104.Literal.Upstream
open Lean Elab Term

/-- Propose two registers from 247 (lower + offset, width) candidates.
Theorems are about the actual Nat words, without trusting the expander. -/
elab "rightRow% " s:num : term => do
  let some u := s.raw.isNatLit? | throwError "expected numeral"
  unless (u >>> (264*247)) == 0 do throwError "out of range"
  let mut a := 0
  let mut b := 0
  for i in [:247] do
    let x := (u >>> (264*i)) % 2^264
    a := a + ((x % 2^231) <<< (512*i))
    b := b + ((x >>> 231) <<< (512*i))
  let ty := Lean.mkConst ``Nat
  let lo ← Lean.Meta.mkAuxDefinition (← mkAuxDeclName `lowerWord) ty (mkRawNatLit a) (compile := false)
  let wd ← Lean.Meta.mkAuxDefinition (← mkAuxDeclName `widthWord) ty (mkRawNatLit b) (compile := false)
  return mkApp4 (Lean.mkConst ``Prod.mk [levelZero,levelZero]) ty ty lo wd

elab "carryWord% " s:num : term => do
  let some u := s.raw.isNatLit? | throwError "expected numeral"
  return mkRawNatLit u
end Joint104.Literal.Upstream
