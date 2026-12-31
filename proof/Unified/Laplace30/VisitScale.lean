import Unified.Laplace30.SchemeShort

/-! Unit-time root bound of order (initial mass)^γ for mass at least one.
The stopped interpolation is the one for the actual weak solution.
No extra stochastic estimate is assumed. -/
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open Unified.Local16 Unified.Local16.RootAux
open SHEClosed.Actual (amplitude amplitude_pred)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open SHEClosed.Conditional (Scheme)
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Laplace30.Coarse.FirstVisit

universe u
set_option maxHeartbeats 650000
variable {α γ : ℝ}

def rootScale (α γ : ℝ) : ℝ≥0∞ :=
  (2 * ClockRoot.heatRadius 1 +
    RootAux.Single.allowance (2 * ClockRoot.rate 1 α) γ + 1) ^ γ

theorem rootScale_fin (ok : Admissible α γ) : rootScale α γ ≠ ∞ := by
  refine ENNReal.rpow_ne_top_of_nonneg ok.pos.le (ENNReal.add_ne_top.mpr ⟨?_, ENNReal.one_ne_top⟩)
  exact ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top (by norm_num) (ClockRoot.radius_fin _),
      RootAux.Single.allowance_finite (ENNReal.mul_ne_top (by norm_num) (ClockRoot.rate_fin _ _))
        ok.pos.le ok.sub⟩

theorem root_algebra (ok : Admissible α γ) {A x y : ℝ≥0∞} (hA : 1 ≤ A)
    (hx : x ≠ ∞) (hm : x ≤ ClockRoot.heatRadius 1 * A + ClockRoot.rate 1 α * y)
    (hi : y ≤ A ^ expL α γ * x ^ expH α γ) :
    y ≤ rootScale α γ * A ^ γ := by
  let h := ClockRoot.heatRadius 1
  let k := ClockRoot.rate 1 α
  let D := 2 * h + RootAux.Single.allowance (2 * k) γ + 1
  obtain ⟨hp,hq,he,_⟩ := exponents ok
  have hD : 1 ≤ D := le_add_self
  have base : A ≤ D*A := le_mul_of_one_le_left' hD
  have bound : x ≤ D*A := by
    rcases le_total x A with le | le
    · exact le.trans base
    have hy : y ≤ x ^ γ := by
      rw [← he, ENNReal.rpow_add_of_nonneg _ _ hp.le hq]
      exact hi.trans (mul_le_mul_left (ENNReal.rpow_le_rpow le hp.le) _)
    have hs : x ≤ 2 * (h*A) + RootAux.Single.allowance (2*k) γ := by
      apply ENNReal.le_of_add_le_add_left hx
      rw [← two_mul]
      refine (mul_le_mul_right (hm.trans (add_le_add le_rfl (mul_le_mul_right hy _))) 2).trans ?_
      rw [mul_add,←mul_assoc 2 (ClockRoot.rate 1 α)]
      refine (add_le_add le_rfl (RootAux.Single.sublinear _ x ok.pos.le ok.sub)).trans_eq ?_
      unfold h k
      ac_rfl
    refine hs.trans ?_
    unfold D
    rw [add_mul,add_mul,mul_assoc 2 h]
    exact (add_le_add le_rfl (le_mul_of_one_le_right' hA)).trans le_self_add
  calc
    y ≤ (D*A) ^ expL α γ * (D*A) ^ expH α γ :=
      hi.trans (mul_le_mul' (ENNReal.rpow_le_rpow base hp.le) (ENNReal.rpow_le_rpow bound hq))
    _ = rootScale α γ * A ^ γ := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ hp.le hq,he, ENNReal.mul_rpow_of_nonneg _ _ ok.pos.le]
      rfl

variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {d : ClockRoot.Driver P F α} {c : Scheme α} {μ : State}
    {X : Paths.Process Ω} {u : Paths.Field Ω}

theorem unit_root (ok : Admissible α γ) (q : d.Equation c γ μ X u)
    (hl : ClockRoot.MassBudget P 1 μ u) (hA : 1 ≤ μ.toMeasure univ) :
    (∫⁻ ω, RegularizedBounds.root α (amplitude c γ u) 1 ω ∂P) ≤
      rootScale α γ * (μ.toMeasure univ) ^ γ := by
  let v := amplitude c γ u
  have hu := (ClockRoot.original q 1).1
  have hv := amplitude_pred c γ hu
  have hf := (ClockRoot.original q 1).2.1
  have hM : μ.toMeasure univ ≤ (μ.mass : ℝ≥0∞) := FiniteMeasure.ennreal_mass.symm.le
  have hs := (ClockRoot.scheme zero_lt_one ok hM q hl).2.1
  refine RootAux.fatou (X := fun n ω => ClockRoot.B 1 α v (n+1) ω ^ (1/α:ℝ))
    (ClockRoot.accrued α v) (ae_of_all _ (ClockRoot.accrued_mono α v))
    hf (fun n => (ClockRoot.B_meas hv).pow_const _) ?_ ?_
  · filter_upwards with ω n he
    change ClockRoot.hit 1 α v (n+1) ω = 1 at he
    unfold ClockRoot.B
    rw [he]
    exact le_rfl
  · intro n
    obtain ⟨N,hn,_⟩ := hs ((n:ℝ)+1) (by positivity)
    have e := hn.estimates
    have h := e.interp
    rw [ENNReal.coe_one,one_mul] at h
    have b := root_algebra ok hA e.R_finite e.mild h
    simpa only [ClockRoot.Y, ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one,
      ENNReal.ofReal_natCast, ENNReal.ofReal_one] using b

theorem path_root (ok : Admissible α γ) (q : SchemePath d c γ μ X u)
    (hA : 1 ≤ μ.toMeasure univ) :
    (∫⁻ ω, RegularizedBounds.root α (amplitude c γ u) 1 ω ∂P) ≤
      rootScale α γ * (μ.toMeasure univ) ^ γ := by
  cases d with
  | white W =>
    change WhitePath W c γ μ X u at q
    have e : ClockRoot.WhiteEquation W c γ μ X u := ⟨q.data,q.equation⟩
    exact unit_root (d := .white W) ok e
      (RegularizedBounds.white_budget q.data (Gaussian.root_input W e) 1) hA
  | marked D =>
    change MarkedPath D c γ μ X u at q
    have e : ClockRoot.MarkedEquation D c γ μ X u := ⟨q.data,q.equation⟩
    exact unit_root (d := .marked D) ok e
      (RegularizedBounds.jump_budget q.data (Stable.root_input e) 1) hA

end Unified.Laplace30.Coarse.FirstVisit
