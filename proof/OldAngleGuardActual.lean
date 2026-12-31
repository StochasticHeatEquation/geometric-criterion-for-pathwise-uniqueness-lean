import Unified.Joint104.CompleteAngles
import OldAngleGuardInterface

/-! Transport the existing angular entry. The family, root, shift count and
the knot function come from the same original operand. The Gaussian interval
in the denominator remains the one exposed by the original domain proof. -/
noncomputable section
namespace L29Grid.OldAngleSemantic.GuardBridge.Actual
open Joint104
open Unified.Theory07.Grid Unified.Theory07.Grid.Fixed
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
set_option exponentiation.threshold 512

def interval (z : Literal.Fixed.I) : Interval := ⟨z.lo,z.hi⟩
def angle (z : Literal.Angle) : Theory05.Table.Angle :=
  ⟨z.j,z.family,z.n,z.nd,z.a,z.ad,z.s⟩
def entry (x : Angular.Entry) : Entry := ⟨angle x.out,x.eps,x.ed⟩
def fam (g : Angular.Family) : Family := ⟨g.flag,g.q,g.b,g.w,g.a,g.b0,g.lam⟩
def guard (u : Literal.Guard) : Guard :=
  ⟨u.j,u.family,u.flag,u.q,u.b,u.w,u.a,u.b0,u.lam,u.n,u.eps⟩
def data (e : Literal.Angular.Extent) : Data :=
  ⟨interval e.root,e.count,interval e.rhoRoot⟩

variable {x : Angular.Entry} {g : Angular.Family}
  {e : Literal.Angular.Extent} {f : ℕ → ℕ}

theorem guardOf_eq (x : Angular.Entry) (g : Angular.Family) :
    guard (Literal.Angular.guardOf x g) = guardOf (entry x) (fam g) := rfl

theorem allowed_iff :
    Angular.Allowed x g ↔ Allowed (entry x) (fam g) := Iff.rfl

theorem scalar_cast (v : Literal.Angle) :
    Literal.Scalar v ↔ Theory05.Table.Scalar (angle v) := Iff.rfl

theorem bounds_iff (u : Literal.Guard) (e : Literal.Angular.Extent) :
    Literal.Angular.Bounds u e ↔ Bounds (guard u) (data e) := Iff.rfl

theorem literal_meets {j i p : ℕ} (h : Literal.Angular.Least j i p) :
    Theory05.meets j i p := least_meets h

theorem literal_power {j i p : ℕ} (hi : i ≤ 8192) (h : Literal.Angular.Least j i p) :
    p = L29Grid.powers j i := least_eq_power hi h

theorem fragment (ha : Angular.Allowed x g) (hs : Literal.Scalar x.out)
    (ho : Literal.AngularCompletion.Operand x.out (Literal.Angular.guardOf x g) e f) :
    Fragment (entry x) (fam g) (data e) f :=
  ⟨ha,hs,ho.2.2.1,ho.2.2.2.1⟩

theorem actual_interface (ha : Angular.Allowed x g) (hs : Literal.Scalar x.out)
    (ho : Literal.AngularCompletion.Operand x.out (Literal.Angular.guardOf x g) e f) :
    Interface (entry x) (fam g) (data e) f :=
  interface_of_fragment (fragment ha hs ho)

theorem raw_weight (ha : Angular.Allowed x g) (hs : Literal.Scalar x.out) :
    let u := Literal.Angular.guardOf x g
    interval (Literal.Angular.rat u.w u.q) = L29Grid.ri (key (fam g)).w :=
  guard_w_interval (fractions (x:=entry x) (g:=fam g) ha hs)

theorem denominator (ha : Angular.Allowed x g) (hs : Literal.Scalar x.out)
    (z : Literal.Fixed.I) :
    let u := Literal.Angular.guardOf x g
    interval (Literal.Fixed.add Literal.Fixed.one
      (Literal.Fixed.mul (Literal.Angular.rat u.w u.q) z)) =
    add one (mul (L29Grid.ri (key (fam g)).w) (interval z)) :=
  scaled_denominator (fractions (x:=entry x) (g:=fam g) ha hs) (interval z)

theorem old_step (h : Fragment (entry x) (fam g) (data e) f) :
    interval (Literal.Angular.stepSize (Literal.Angular.guardOf x g) e) =
      oldRho (asExtent h.allowed h.scalar h.bounds) := by
  rw [← stepSize_eq h.allowed h.scalar h.bounds]
  unfold Literal.Angular.stepSize stepSize
  by_cases h0 : Literal.Angular.limit (Literal.Angular.guardOf x g) = 0
  · rw [ite_eq_left h0,ite_eq_left (show radius (guardOf (entry x) (fam g)) = 0 from h0)]
    rfl
  · rw [ite_eq_right h0,ite_eq_right (show radius (guardOf (entry x) (fam g)) ≠ 0 from h0)]
    rfl

def literalCoeff (u : Literal.Guard) (e : Literal.Angular.Extent) : Theory05.Fixed.Coeff :=
  ⟨castI (interval (Literal.Angular.lambda u)),
    castI (interval (Literal.Angular.rat u.b u.q)),
    castI (interval (Literal.Angular.rat u.a u.q)),
    castI (interval (Literal.Angular.rat u.b0 u.q)),
    castI (interval (Literal.Angular.stepSize u e))⟩

theorem literal_coeff_eq (h : Fragment (entry x) (fam g) (data e) f) :
    literalCoeff (Literal.Angular.guardOf x g) e =
      oldCoeff (asExtent h.allowed h.scalar h.bounds) := by
  rw [literalCoeff,old_step h,oldCoeff]
  by_cases hj : x.out.j = 0
  · rw [Literal.Angular.lambda, ite_eq_left (show (Literal.Angular.guardOf x g).j = 0 from hj),
      ite_eq_left (show (entry x).out.j = 0 from hj)]
    rfl
  · rw [Literal.Angular.lambda, ite_eq_right (show (Literal.Angular.guardOf x g).j ≠ 0 from hj),
      ite_eq_right (show (entry x).out.j ≠ 0 from hj)]
    rfl

theorem literal_compatible (h : Fragment (entry x) (fam g) (data e) f) :
    Theory05.Fixed.compatible (literalCoeff (Literal.Angular.guardOf x g) e)
      (Theory05.Universal.general_used x.out.j (L29Grid.param (key (fam g)) x.out.j)) := by
  rw [literal_coeff_eq h]
  exact old_coeff_sound _

def Domains (x : Angular.Entry) (g : Angular.Family) (e : Literal.Angular.Extent) : Prop :=
  ∀ k ≤ e.count.toNat, ∀ second : Bool,
    let z := Literal.AngularCompletion.gaussian (Literal.AngularCompletion.nodeArgument k second)
    0 < (Literal.Angular.guardOf x g).q ∧
    0 < (add one (betaI x.out.j)).lo ∧
    0 < (add one (mul (L29Grid.ri (key (fam g)).w) (interval z))).lo

structure Evidence (x : Angular.Entry) (g : Angular.Family)
    (e : Literal.Angular.Extent) (f : ℕ → ℕ) : Prop where
  family : Angular.family x.out.family = some g
  allowed : Angular.Allowed x g
  scalar : Literal.Scalar x.out
  operand : Literal.AngularCompletion.Operand x.out (Literal.Angular.guardOf x g) e f
  orientation : Literal.Angular.Orientation (Literal.Angular.guardOf x g) e
  domains : Domains x g e
  converted : Interface (entry x) (fam g) (data e) f

theorem of_evaluated (h : Literal.AngularCompletion.Evaluated x e) :
    ∃ g f, Evidence x g e f := by
  obtain ⟨g,f,hg,ha,hs,ho,hor,hd⟩ := h
  refine ⟨g,f,hg,ha,hs,ho,hor,?_,actual_interface ha hs ho⟩
  intro k hk second
  obtain ⟨hq,hb,hw⟩ := hd k hk second
  refine ⟨hq,hb,?_⟩
  rw [← denominator ha hs]
  exact hw

theorem at_position (i : ℕ) (hi : i < 2426) :
    ∃ raw x e g f, Raw.inputs[i]? = some raw ∧ Angular.entries[i]? = some x ∧
      Literal.Angular.bounds[i]? = some e ∧ Raw.relate raw x ∧
      Literal.AngularCompletion.Evaluated x e ∧ Evidence x g e f := by
  obtain ⟨raw,x,e,hr,hx,he,hb,h⟩ := Angular.byPosition i hi
  obtain ⟨g,f,hv⟩ := of_evaluated h
  exact ⟨raw,x,e,g,f,hr,hx,he,hb,h,hv⟩

theorem at_key {k : Theory01.Usage.Pair} (a : Angular.AtKey k x) :
    ∃ i : ℕ, ∃ raw e g f, Raw.inputs[i]? = some raw ∧ Angular.entries[i]? = some x ∧
      Literal.Angular.bounds[i]? = some e ∧ Raw.relate raw x ∧
      Literal.AngularCompletion.Evaluated x e ∧ Evidence x g e f := by
  obtain ⟨i,raw,e,hr,hx,he,hb,h⟩ := Angular.byKey a
  obtain ⟨g,f,hv⟩ := of_evaluated h
  exact ⟨i,raw,e,g,f,hr,hx,he,hb,h,hv⟩

end L29Grid.OldAngleSemantic.GuardBridge.Actual

namespace L29Grid.OldAngleSemantic.GuardBridge.Actual
set_option pp.fullNames true
#check @guardOf_eq
#print axioms guardOf_eq
#check @allowed_iff
#print axioms allowed_iff
#check @scalar_cast
#print axioms scalar_cast
#check @bounds_iff
#print axioms bounds_iff
#check @literal_meets
#print axioms literal_meets
#check @literal_power
#print axioms literal_power
#check @fragment
#print axioms fragment
#check @actual_interface
#print axioms actual_interface
#check @raw_weight
#print axioms raw_weight
#check @denominator
#print axioms denominator
#check @old_step
#print axioms old_step
#check @literal_coeff_eq
#print axioms literal_coeff_eq
#check @literal_compatible
#print axioms literal_compatible
#check @of_evaluated
#print axioms of_evaluated
#check @at_position
#print axioms at_position
#check @at_key
#print axioms at_key
end L29Grid.OldAngleSemantic.GuardBridge.Actual
