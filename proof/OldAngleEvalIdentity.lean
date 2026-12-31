import OldAngleNodeActual

noncomputable section
namespace L29Grid.OldAngleSemantic.OldCacheLift
open Unified.Theory07.Grid Unified.Theory07.Grid.Fixed
open Theory05.Universal
open Classical
set_option maxHeartbeats 500000
set_option maxRecDepth 16384
set_option exponentiation.threshold 12500
set_option linter.unusedSimpArgs false
attribute [local irreducible] Joint104.Literal.AngularCompletion.expI Joint104.Literal.AngularCompletion.logI LegacyLogExp.expI LegacyLogExp.logI

theorem castOld_one : castOld Joint104.Literal.Fixed.one = Theory05.Fixed.point 1 := rfl

/-- Reuse old field atoms as opaque symbolic values rather than expanding
their large fixed-point expression in an equality checker. -/
structure OldFieldAtoms where
  t : OI
  g : OI
  W : OI
  a : OI
  v : OI

namespace OF
open Joint104.Literal.Fixed
def atoms (j : Nat) (w t : OI) : OldFieldAtoms :=
  let beta := Joint104.Literal.Angular.rat j 1000
  let h := divide one (add one beta)
  let d := divide (add one (neg beta)) (add one beta)
  let y := mul t t
  let z := Joint104.Literal.AngularCompletion.expI (divInt (neg y) 2)
  let wz := mul w z
  let den := add one wz
  let u := divide wz den
  let f := Joint104.Literal.AngularCompletion.expI
    (add (divInt (mul d y) 2) (neg (mul h (Joint104.Literal.AngularCompletion.logI den))))
  ⟨t,z,f,add d (mul h u),mul (mul h u) (add one (neg u))⟩

def mapAtoms (r : OldFieldAtoms) : Theory05.Fixed.Fields :=
  ⟨castOld r.t,castOld r.g,castOld r.W,castOld r.a,castOld r.v⟩

def applyL (u : Old.Guard) (e : Old.Extent) (x0 x1 x2 x3 x4 : OI) : Old.Poly :=
  let l := Joint104.Literal.Angular.lambda u
  let b := Joint104.Literal.Angular.rat u.b u.q
  let a := Joint104.Literal.Angular.rat u.a u.q
  let B := Joint104.Literal.Angular.rat u.b0 u.q
  let step := Joint104.Literal.Angular.stepSize u e
  let c := mul (mul (mul (point 2) l) b) step
  let q := mul (mul (neg l) b) (mul step step)
  ⟨add (add (add x0 (neg (mul l x2))) (mul a x3)) (mul B x4),mul c x1,mul q x0⟩

def evalAtoms (u : Old.Guard) (e : Old.Extent) (r : OldFieldAtoms) (second : Bool) : Old.Poly :=
  let y := mul r.t r.t
  if second then
    let j := add r.a (neg one)
    let p := add r.a (mul y (add (mul r.a r.a) (neg r.v)))
    let q := add j (mul y (add (mul j j) (neg r.v)))
    applyL u e (mul r.W p) (mul (mul r.t r.W) (add (mul (point 2) r.a) p))
      (mul r.W (add (point 2) (mul y (add (mul (point 4) r.a) p))))
      (mul (mul r.W r.g) q)
      (mul (mul r.W r.g) (add (point 2) (mul y (add (mul (point 4) j) q))))
  else applyL u e r.W (mul r.t r.W) (mul y r.W) (mul r.W r.g) (mul (mul y r.W) r.g)

theorem mapAtoms_eq (j : Nat) (w t : OI) :
  mapAtoms (atoms j w t) = oldFields j w t := rfl

theorem cast_applyL (u : Old.Guard) (e : Old.Extent) (x0 x1 x2 x3 x4 : OI) :
    castPoly (applyL u e x0 x1 x2 x3 x4) =
      Theory05.Fixed.linear (literalCoeff u e) (castOld x0) (castOld x1)
        (castOld x2) (castOld x3) (castOld x4) := by
  unfold applyL castPoly Theory05.Fixed.linear literalCoeff
  simp only [castOld_add,castOld_mul,castOld_neg,castOld_point,Theory05.Fixed.sub]

theorem cast_evalAtoms (u : Old.Guard) (e : Old.Extent) (r : OldFieldAtoms) (second : Bool) :
    castPoly (evalAtoms u e r second) = LegacyLinear.eval (literalCoeff u e) (mapAtoms r) second := by
  cases second
  · rw [LegacyLinear.eval_first]
    unfold evalAtoms Theory05.Fixed.firstI
    simp only [Bool.false_eq_true,ite_false,cast_applyL,castOld_mul,mapAtoms]
  · rw [LegacyLinear.eval_second]
    unfold evalAtoms Theory05.Fixed.secondI
    simp only [ite_true,cast_applyL,castOld_add,castOld_neg,castOld_mul,castOld_point,mapAtoms,
      Theory05.Fixed.sub,castOld_one]
end OF

attribute [local irreducible] Joint104.Literal.Fixed.add Joint104.Literal.Fixed.neg
  Joint104.Literal.Fixed.mul Joint104.Literal.Fixed.divide Joint104.Literal.Fixed.divInt
  Joint104.Literal.Angular.rat

/-- This comparison stays entirely in the OLD interval type and treats the
arithmetic primitive functions as symbolic; only evaluator syntax is checked. -/
theorem old_eval_syntax (u : Old.Guard) (e : Old.Extent) (t : OI) (second : Bool) :
    Joint104.Literal.AngularCompletion.evaluate u e t second =
      OF.evalAtoms u e (OF.atoms u.j (Joint104.Literal.Angular.rat u.w u.q) t) second := by
  cases second <;>
    unfold Joint104.Literal.AngularCompletion.evaluate OF.evalAtoms OF.atoms OF.applyL <;>
    simp only [Bool.false_eq_true,ite_false,ite_true,HAdd.hAdd,Add.add,HMul.hMul,Mul.mul,
      HSub.hSub,Sub.sub,HDiv.hDiv,Div.div,Neg.neg,
      Joint104.Literal.AngularCompletion.gridAdd,Joint104.Literal.AngularCompletion.gridMul,
      Joint104.Literal.AngularCompletion.gridNeg,Joint104.Literal.AngularCompletion.gridSub,
      Joint104.Literal.AngularCompletion.gridDiv,Joint104.Literal.Angular.lambda,
      Joint104.Literal.Angular.stepSize,Joint104.Literal.Angular.limit,
      Joint104.Literal.AngularCompletion.radius] <;> rfl

theorem eval_eq (u : Old.Guard) (e : Old.Extent) (t : OI) (second : Bool) :
    castPoly (Joint104.Literal.AngularCompletion.evaluate u e t second) =
      LegacyLinear.eval (literalCoeff u e)
        (oldFields u.j (Joint104.Literal.Angular.rat u.w u.q) t) second := by
  rw [old_eval_syntax,OF.cast_evalAtoms,OF.mapAtoms_eq]

theorem actual_eval_identity : EvalIdentity := eval_eq

#print axioms OF.mapAtoms_eq
#print axioms OF.cast_applyL
#print axioms OF.cast_evalAtoms
#print axioms old_eval_syntax
#print axioms actual_eval_identity
end L29Grid.OldAngleSemantic.OldCacheLift
