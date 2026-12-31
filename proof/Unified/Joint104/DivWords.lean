import Unified.Joint104.MemoWords

-- Upstream/WordsDiv
namespace Joint104.Literal.ControlPack
open Lean Elab Term
open Table
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536

/-- Last two panels use packed words shifted by eleven bits in the input
source. Equality to the original list is checked below for both panels. -/
elab "dividedWords% " src:ident : term => do
  let nm ← resolveGlobalConstNoOverload src
  let some e := (← getConstInfo nm).value? | throwError "expected mapped panel"
  unless e.isAppOf ``List.map do throwError "expected map"
  let mut rest := e.appArg!
  let mut zs := #[]
  while rest.isLet do
    rest := rest.letBody!.instantiate1 rest.letValue!
  while rest.isAppOfArity ``List.cons 3 do
    let some u := rest.appFn!.appArg!.appFn!.appArg!.rawNatLit? | throwError "expected numeral"
    zs := zs.push (mkNatLit (u / 2048))
    rest := rest.appArg!
    while rest.isLet do
      rest := rest.letBody!.instantiate1 rest.letValue!
  unless rest.isAppOf ``List.nil do throwError "expected nil"
  let c := mkApp (Lean.mkConst ``List.cons [levelZero]) (Lean.mkConst ``Nat)
  return zs.toList.foldr (fun z xs => mkApp2 c z xs) rest

noncomputable def unpacked53 : List Nat := dividedWords% data53
noncomputable def unpacked54 : List Nat := dividedWords% data54
theorem restored53 : unpacked53 = data53 := by decide +kernel
theorem restored54 : unpacked54 = data54 := by decide +kernel
#print axioms restored53
#print axioms restored54
end Joint104.Literal.ControlPack
