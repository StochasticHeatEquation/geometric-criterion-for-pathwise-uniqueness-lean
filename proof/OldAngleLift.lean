import Unified.Joint104.ScanGrid
import OldAngleWitness

noncomputable section
namespace L29Grid.OldAngleSemantic.OldCacheLift
open Unified.Theory07.Grid Unified.Theory07.Grid.Fixed
open Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 12500

abbrev OI := Joint104.Literal.Fixed.I
def lift (a : OI) : Interval := ⟨a.lo,a.hi⟩

theorem lift_point (a : Int) : lift (Joint104.Literal.Fixed.point a) = point a := rfl
theorem lift_add (a b : OI) : lift (Joint104.Literal.Fixed.add a b) = add (lift a) (lift b) := rfl
theorem lift_neg (a : OI) : lift (Joint104.Literal.Fixed.neg a) = neg (lift a) := rfl
theorem lift_mul (a b : OI) : lift (Joint104.Literal.Fixed.mul a b) = mul (lift a) (lift b) := rfl
theorem lift_inv (a : OI) : lift (Joint104.Literal.Fixed.inv a) = inv (lift a) := rfl
theorem lift_divInt (a : OI) (k : Int) :
    lift (Joint104.Literal.Fixed.divInt a k) = divInt (lift a) k := rfl
theorem lift_divide (a b : OI) :
    lift (Joint104.Literal.Fixed.divide a b) = divide (lift a) (lift b) := rfl
theorem lift_rat (a q : Int) :
    lift (Joint104.Literal.Angular.rat a q) = rat a q := rfl

theorem interval_ext {a b : Interval} (ha : a.lo = b.lo) (hb : a.hi = b.hi) : a = b := by
  cases a
  cases b
  cases ha
  cases hb
  rfl

namespace AC
open Joint104.Literal.AngularCompletion

/-- The copied literal old expressions and actual cached old source
definitions are the same arbitrary-variable arithmetic. -/
theorem odds_down_literal (z : Nat) :
    Joint104.Literal.AngularCompletion.oddsDown z = LegacyOddsDown.oddsDown z := by rfl
theorem odds_up_literal (z : Nat) :
    Joint104.Literal.AngularCompletion.oddsUp z = LegacyOddsUp.oddsUp z := by rfl
theorem series_down_literal (y : Nat) :
    Joint104.Literal.AngularCompletion.seriesDown y = LegacySeriesDown.seriesDown y := by rfl

/-- This is the last isolated symbolic source lift still open. It is NOT
a new mathematical assumption and must be discharged from the precise old
literal proof before claiming the old angular adapter complete. -/
def UpperSeriesIdentity : Prop := ∀ y : Nat,
  Joint104.Literal.AngularCompletion.seriesUp y =
    LegacySeriesUpCompressed.seriesUp y

theorem lift_logUnit (x : OI) :
    lift (Joint104.Literal.AngularCompletion.logUnit x) =
      LegacyLogExp.logUnit (lift x) := by
  unfold Joint104.Literal.AngularCompletion.logUnit LegacyLogExp.logUnit
  dsimp only
  rw [odds_down_literal,odds_up_literal]
  rfl

theorem lift_logAt (n : Int) :
    lift (Joint104.Literal.AngularCompletion.logAt n) = LegacyLogExp.logAt n := by
  unfold Joint104.Literal.AngularCompletion.logAt LegacyLogExp.logAt
  dsimp only
  rw [lift_add,lift_logUnit,lift_mul,lift_point,lift_logUnit]
  congr 2
  split <;> rfl

theorem lift_logI (x : OI) :
    lift (Joint104.Literal.AngularCompletion.logI x) = LegacyLogExp.logI (lift x) := by
  have h₁ := congrArg Interval.lo (lift_logAt x.lo)
  have h₂ := congrArg Interval.hi (lift_logAt x.hi)
  change (Joint104.Literal.AngularCompletion.logAt x.lo).lo = (LegacyLogExp.logAt x.lo).lo at h₁
  change (Joint104.Literal.AngularCompletion.logAt x.hi).hi = (LegacyLogExp.logAt x.hi).hi at h₂
  change (⟨(Joint104.Literal.AngularCompletion.logAt x.lo).lo,
    (Joint104.Literal.AngularCompletion.logAt x.hi).hi⟩ : Interval) =
    ⟨(LegacyLogExp.logAt x.lo).lo,(LegacyLogExp.logAt x.hi).hi⟩
  rw [h₁,h₂]

theorem old_sq_eq (bias a n : Nat) :
    Joint104.Literal.AngularCompletion.sq bias a n = LegacyLogExp.sq bias a n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Joint104.Literal.AngularCompletion.sq,LegacyLogExp.sq,ih]; rfl

theorem lift_expAt (upper : UpperSeriesIdentity) (n : Int) :
    lift (Joint104.Literal.AngularCompletion.expAt n) = LegacyLogExp.expAt n := by
  unfold Joint104.Literal.AngularCompletion.expAt LegacyLogExp.expAt
  dsimp only
  rw [series_down_literal,upper,old_sq_eq,old_sq_eq]
  split <;> rfl

theorem lift_expI (upper : UpperSeriesIdentity) (x : OI) :
    lift (Joint104.Literal.AngularCompletion.expI x) = LegacyLogExp.expI (lift x) := by
  have h₁ := congrArg Interval.lo (lift_expAt upper x.lo)
  have h₂ := congrArg Interval.hi (lift_expAt upper x.hi)
  exact interval_ext h₁ h₂
end AC

#print axioms lift_rat
#print axioms AC.odds_down_literal
#print axioms AC.odds_up_literal
#print axioms AC.series_down_literal
#print axioms AC.lift_logI
#print axioms AC.lift_expI
end L29Grid.OldAngleSemantic.OldCacheLift
