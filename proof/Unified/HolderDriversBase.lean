import Unified.RegularCoupling
import Mathlib.Probability.ConditionalProbability

/-! Conditional scalar estimates. The driver retains its original probability space.
The clock of a field stopped at zero vanishes outside the conditioning event. -/
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Regular
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {τ : Ω → WithTop ℝ≥0} {B : Set Ω}

/-- Transfer an unconditional moment estimate without an additive constant.
The event A need not lie inside B, so this includes T = 0. -/
theorem cond_clock_bound (hB : MeasurableSet B)
    (hz : ∀ ω ∉ B, τ ω = 0) {A : Set Ω} {Y : Ω → ℝ≥0∞}
    {H : ℝ≥0 → Ω → ℝ → ℝ} {a p : ℝ} (ha : 0 < a) (hp : 0 < p)
    {T : ℝ≥0} {C : ℝ≥0∞}
    (h : (∫⁻ ω in A, Y ω ∂P) ≤ C * ∫⁻ ω, Tail.clock a 0 T (stopField τ H) ω ^ p ∂P) :
    (∫⁻ ω in A, Y ω ∂P[|B]) ≤ C * ∫⁻ ω, Tail.clock a 0 T (stopField τ H) ω ^ p ∂P[|B] := by
  have he : (∫⁻ ω in B, Tail.clock a 0 T (stopField τ H) ω ^ p ∂P) =
      ∫⁻ ω, Tail.clock a 0 T (stopField τ H) ω ^ p ∂P := by
    rw [← lintegral_indicator hB]
    apply lintegral_congr
    intro ω
    by_cases hw : ω ∈ B
    · exact indicator_of_mem hw _
    rw [indicator_of_notMem hw]
    have hh (s : ℝ≥0) (y : ℝ) : stopField τ H s ω y = 0 := by
      unfold stopField
      rw [hz ω hw,← WithTop.coe_zero]
      split_ifs with h'
      · exact (h'.1.not_ge (WithTop.coe_le_coe.mp h'.2)).elim
      · rfl
    simp only [Tail.clock,hh,eNorm_zero,ENNReal.zero_rpow_of_pos ha,
      lintegral_zero,ENNReal.zero_rpow_of_pos hp]
  rw [ProbabilityTheory.cond,Measure.restrict_smul,lintegral_smul_measure,
    lintegral_smul_measure,smul_eq_mul,smul_eq_mul,he,mul_left_comm C]
  exact mul_le_mul_right ((lintegral_mono' (Measure.restrict_mono (s := A)
    (s' := A) Subset.rfl (Measure.restrict_le_self (s := B))) le_rfl).trans h) _

end Unified.Regular
