import Lean
import Unified.Joint104.MatrixA

-- Numeral
namespace Joint104.Literal.Block
open Lean Elab Term
elab "inlineWide%" t:ident : term => do
  let name ← resolveGlobalConstNoOverload t
  let some expr := (← getConstInfo name).value? | throwError "expected definition"
  let mut rest := expr.appArg!
  let mut z := 0
  while rest.isAppOfArity ``List.cons 3 do
    let some u := rest.appFn!.appArg!.appFn!.appArg!.rawNatLit? | throwError "expected numeral"
    z := (z <<< 7904) + u
    rest := rest.appArg!
  unless rest.isAppOf ``List.nil do throwError "expected end of block"
  return mkRawNatLit z
end Joint104.Literal.Block
