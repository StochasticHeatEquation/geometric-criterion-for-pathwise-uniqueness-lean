import OldAngleLift
import Unified.Joint104.ScanDomain

noncomputable section
namespace L29Grid.OldAngleSemantic.OldCacheLift
open Unified.Theory07.Grid Unified.Theory07.Grid.Fixed
open Theory05.Universal
open Classical
set_option maxHeartbeats 700000
attribute [local irreducible] Joint104.Literal.AngularCompletion.expI Joint104.Literal.AngularCompletion.logI LegacyLogExp.expI LegacyLogExp.logI
set_option maxRecDepth 16384
set_option exponentiation.threshold 12500

namespace Old
abbrev Guard := Joint104.Literal.Guard
abbrev Extent := Joint104.Literal.Angular.Extent
abbrev Poly := Joint104.Literal.AngularCompletion.Poly
abbrev Node := Joint104.Literal.AngularCompletion.Node
end Old

def castOld (a : OI) : Theory05.Interval := L29Grid.castI (lift a)
theorem castOld_add (a b : OI) : castOld (Joint104.Literal.Fixed.add a b) =
    Theory05.Fixed.add (castOld a) (castOld b) := rfl
theorem castOld_neg (a : OI) : castOld (Joint104.Literal.Fixed.neg a) = Theory05.Fixed.neg (castOld a) := rfl
theorem castOld_mul (a b : OI) : castOld (Joint104.Literal.Fixed.mul a b) =
    Theory05.Fixed.mul (castOld a) (castOld b) := rfl
theorem castOld_point (a : Int) : castOld (Joint104.Literal.Fixed.point a) = Theory05.Fixed.point a := rfl

def literalCoeff (u : Old.Guard) (e : Old.Extent) : Theory05.Fixed.Coeff :=
  ⟨castOld (Joint104.Literal.Angular.lambda u),castOld (Joint104.Literal.Angular.rat u.b u.q),
    castOld (Joint104.Literal.Angular.rat u.a u.q),castOld (Joint104.Literal.Angular.rat u.b0 u.q),
    castOld (Joint104.Literal.Angular.stepSize u e)⟩

def castPoly (p : Old.Poly) : Theory05.Triple Theory05.Interval :=
  ⟨castOld p.a,castOld p.b,castOld p.c⟩
def castNode (p : Old.Node) : Theory05.Node := (castPoly p.1,castPoly p.2)

def oldFields (j : Nat) (w t : OI) : Theory05.Fixed.Fields :=
  let beta := Joint104.Literal.Angular.rat j 1000
  let h := Joint104.Literal.Fixed.divide Joint104.Literal.Fixed.one
    (Joint104.Literal.Fixed.add Joint104.Literal.Fixed.one beta)
  let d := Joint104.Literal.Fixed.divide
    (Joint104.Literal.Fixed.add Joint104.Literal.Fixed.one (Joint104.Literal.Fixed.neg beta))
    (Joint104.Literal.Fixed.add Joint104.Literal.Fixed.one beta)
  let y := Joint104.Literal.Fixed.mul t t
  let z := Joint104.Literal.AngularCompletion.expI
    (Joint104.Literal.Fixed.divInt (Joint104.Literal.Fixed.neg y) 2)
  let wz := Joint104.Literal.Fixed.mul w z
  let den := Joint104.Literal.Fixed.add Joint104.Literal.Fixed.one wz
  let u := Joint104.Literal.Fixed.divide wz den
  let f := Joint104.Literal.AngularCompletion.expI
    (Joint104.Literal.Fixed.add
      (Joint104.Literal.Fixed.divInt (Joint104.Literal.Fixed.mul d y) 2)
      (Joint104.Literal.Fixed.neg (Joint104.Literal.Fixed.mul h
          (Joint104.Literal.AngularCompletion.logI den))))
  ⟨castOld t,castOld z,castOld f,
    castOld (Joint104.Literal.Fixed.add d (Joint104.Literal.Fixed.mul h u)),
    castOld (Joint104.Literal.Fixed.mul (Joint104.Literal.Fixed.mul h u)
      (Joint104.Literal.Fixed.add Joint104.Literal.Fixed.one (Joint104.Literal.Fixed.neg u)))⟩

theorem lift_one : lift Joint104.Literal.Fixed.one = one := rfl

theorem oldFields_eq (upper : AC.UpperSeriesIdentity) (j : Nat) (w t : OI) :
    oldFields j w t = rawField j (lift w) (lift t) := by
  simp only [oldFields,castOld,AC.lift_expI upper,AC.lift_logI,lift_mul,lift_neg,lift_add,
    lift_divInt,lift_divide,lift_one,lift_rat,rawField,rawU,rawWG,rawDen,rawGi,
    oldH,oldA,betaI,sub]

/-- Explicitly isolated exact structural evaluator identity, pending
separate old-only symbolic proof. This is not an additional mathematical
hypothesis of the original certificate. -/
def EvalIdentity : Prop :=
  ∀ (u : Old.Guard) (e : Old.Extent) (t : OI) (second : Bool),
    castPoly (Joint104.Literal.AngularCompletion.evaluate u e t second) =
      LegacyLinear.eval (literalCoeff u e)
        (oldFields u.j (Joint104.Literal.Angular.rat u.w u.q) t) second

theorem point_eq (i : Nat) :
    lift (Joint104.Literal.AngularCompletion.nodeArgument i false) = rawPoint i := rfl
theorem cell_eq (i : Nat) :
    lift (Joint104.Literal.AngularCompletion.nodeArgument i true) = rawCell i := rfl

theorem gaussian_eq (upper : AC.UpperSeriesIdentity) (t : OI) :
    lift (Joint104.Literal.AngularCompletion.gaussian t) = rawGi (lift t) := by
  unfold Joint104.Literal.AngularCompletion.gaussian rawGi
  rw [AC.lift_expI upper,lift_divInt,lift_neg,lift_mul]

/-- Old node stores P and corrected P-Q/131072, not raw Q. -/
theorem node_pair_eq (u : Old.Guard) (e : Old.Extent) (i : Nat) :
    castNode (Joint104.Literal.AngularCompletion.node u e i) =
      Theory05.Fixed.pair
        (castPoly (Joint104.Literal.AngularCompletion.evaluate u e
          (Joint104.Literal.AngularCompletion.nodeArgument i false) false))
        (castPoly (Joint104.Literal.AngularCompletion.evaluate u e
          (Joint104.Literal.AngularCompletion.nodeArgument i true) true)) := by
  unfold Joint104.Literal.AngularCompletion.node castNode castPoly castOld lift Theory05.Fixed.pair Theory05.Fixed.correctionI
  rfl

#print axioms oldFields_eq
#print axioms point_eq
#print axioms cell_eq
#print axioms gaussian_eq
#print axioms node_pair_eq
end L29Grid.OldAngleSemantic.OldCacheLift
