import Unified.Local18.LowGrid

/-! Control of recovery from arbitrarily small grid observations. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open Unified.Shift
open scoped NNReal ENNReal

namespace Unified.Local18
local notation "FM" => FiniteMeasure ℝ
universe v

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {Y : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}


variable (ad : ∀ s, Measurable[F s] (Y s)) (hi : ∀ s, Integrable (Y s) P)
    (test : ∀ s ≤ T, ∀ B, MeasurableSet[F s] B →
      (∫ ω in B, Y T ω ∂P) ≤ ∫ ω in B, Y s ω ∂P)
    (d : ℕ → ℝ≥0) (hd : ∀ i, d i ≤ T) (hn : ∀ ω, 0 ≤ Y T ω)

include ad hi test hd hn

theorem low_rebound {ε : ℝ} (he : 0 ≤ ε) (δ : ℝ) :
    δ * P.real ({ω | δ ≤ Y T ω} ∩ {ω | ∃ i, Y (d i) ω < ε}) ≤ ε := by
  have hm : MeasurableSet {ω | δ ≤ Y T ω} :=
    measurableSet_le measurable_const ((ad T).mono (F.le T) le_rfl)
  rw [← measureReal_restrict_apply hm]
  exact (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hn) (hi T).integrableOn δ).trans
    (low_cost ad hi test d hd he)

theorem low_limit :
    ∀ᵐ ω ∂P, (∀ ε : ℝ, 0 < ε → ∃ i, Y (d i) ω < ε) → Y T ω = 0 := by
  let e := fun n : ℕ => 1 / ((n:ℝ) + 1)
  let D := ⋂ n, {ω | ∃ i, Y (d i) ω < e n}
  have md : MeasurableSet D := by
    refine MeasurableSet.iInter fun n => ?_
    simp only [ofPred_exists]
    exact MeasurableSet.iUnion fun i =>
      measurableSet_lt ((ad _).mono (F.le _) le_rfl) measurable_const
  have le (n : ℕ) : (∫ ω in D, Y T ω ∂P) ≤ e n := by
    refine le_trans ?_ (low_cost ad hi test d hd (ε := e n) (by unfold e; positivity))
    exact setIntegral_mono_set (hi T).integrableOn (ae_of_all _ hn)
      (ae_of_all _ fun ω h => mem_iInter.mp h n)
  have eq : (∫ ω in D, Y T ω ∂P) = 0 :=
    le_antisymm (ge_of_tendsto tendsto_one_div_add_atTop_nhds_zero_nat
      (Eventually.of_forall le)) (integral_nonneg hn)
  have a := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hn) (hi T).integrableOn).mp eq
  filter_upwards [(ae_restrict_iff' md).mp a] with ω h all
  exact h (mem_iInter.mpr fun n => all (e n) (by unfold e; positivity))

end Unified.Local18
