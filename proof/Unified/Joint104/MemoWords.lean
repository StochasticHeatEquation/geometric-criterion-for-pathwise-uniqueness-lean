import Lean
import Unified.Joint104.Transposed

-- Upstream/Words
namespace Joint104.Literal.ControlPack
open Lean Elab Term

/-- Emit a proposed cache of the transposed 110 by 4940 scaled integers.
The certificate is the separate proof of byH for each source panel. -/
elab "transposeMemo% " t:ident,+ : term => do
  let mut acc := Array.replicate 4940 (0:Nat)
  let mut h := 0
  for id in t.getElems do
    let name ← resolveGlobalConstNoOverload id
    let some e := (← getConstInfo name).value? | throwError "expected panel"
    let mut rest := e
    let mut j := 0
    while rest.isLet do
      rest := rest.letBody!.instantiate1 rest.letValue!
    while rest.isAppOfArity ``List.cons 3 do
      let some u := rest.appFn!.appArg!.appFn!.appArg!.rawNatLit? | throwError "expected numeral"
      for q in [:60] do
        if j < 108680 then
          let a := ((u >>> (64*q)) % 2^64) ^^^ (2^63)
          let v := ((a + 2^56 - 2^63) <<< 174)
          let k := j%4940
          acc := acc.modify k (fun x => x + (v <<< ((h+j/4940)*512)))
          j := j+1
      rest := rest.appArg!
      while rest.isLet do
        rest := rest.letBody!.instantiate1 rest.letValue!
    unless j == 108680 && rest.isAppOf ``List.nil do throwError "bad panel {name} {j}"
    h := h+22
  unless h == 110 do throwError "expected five panels"
  let ty := Lean.mkConst ``Nat
  let cons := mkApp (Lean.mkConst ``List.cons [levelZero]) ty
  let nil := mkApp (Lean.mkConst ``List.nil [levelZero]) ty
  let mut packed := #[]
  for v in acc do
    let nm ← mkAuxDeclName `register
    let z ← Lean.Meta.mkAuxDefinition nm ty (mkRawNatLit v) (compile := false)
    packed := packed.push z
  let words : List Expr := (List.range 20).map fun j =>
    (List.range 247).foldr (fun k xs => mkApp2 cons (packed[k*20+j]!) xs) nil
  let ty' := mkApp (Lean.mkConst ``List [levelZero]) ty
  let cons' := mkApp (Lean.mkConst ``List.cons [levelZero]) ty'
  let nil' := mkApp (Lean.mkConst ``List.nil [levelZero]) ty'
  return words.foldr (fun v xs => mkApp2 cons' v xs) nil'
end Joint104.Literal.ControlPack
