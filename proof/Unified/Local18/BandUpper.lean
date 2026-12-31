import Unified.Local18.BandLimit
import Unified.Local18.KernelDriver

/-!
Canonical hit estimate with the positive-pole inequality from
CriticalGeometry.heatDescent. The terminal estimate is deduced here.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace Unified.Local18

local notation "FM" => FiniteMeasure ℝ

def positiveBands (Q : Kernel FM FM) (k γ C : ℝ) : Prop :=
  ∀ μ : FM, μ ≠ 0 → ∀ᵐ x ∂spatial, bandAt (Q μ) μ k x γ C

theorem bands_unit_upper.{v} (K : ℝ≥0 → Kernel FM FM) [IsMarkovKernel (K 1)]
    {γ k C A R : ℝ} (sm : uniformSmooth (K 1)) (ord : orderedSamples.{v} (K 1))
    (zero : K 1 0 = Measure.dirac 0) (me : MeasurableSet unitEvent)
    (bands : positiveBands (K 1) k γ C) (surv : positiveSurvival (K 1) A R)
    (ha : 0 ≤ A) (hr : 0 < R) (hc : 0 ≤ C) (hg : 0 ≤ γ) (hg' : γ < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ μ : FM,
      (∫ ν, unitEvent.indicator (fun _ => (1 : ℝ)) ν ∂K 1 μ) ≤ B * weight μ := by
  obtain ⟨q,β,L,hq,hb,hl,h⟩ := sm
  have hq0 := zero_lt_one.trans_le hq
  have reg := fun μ hm => regular_from_smooth (h μ hm) hq0 hb hl
  have hp : PositiveInputs (K 1) γ (bandRate C) 2 q β L :=
    ⟨reg, positiveOrder_of_samples reg ord,
      fun μ hm => edge_from_smooth trace_at_lags (h μ hm) (scale_pos μ) hq0 hb hl,
      fun μ hm => (bands μ hm).mono fun _ b => descent_of_bands hc hg hg' (reg μ hm) b⟩
  obtain ⟨ζ,B,hz,hB,inp⟩ := from_positive zero me hp hq hb hl (by norm_num)
  exact unitHit_upper_of_intervals K inp (survival_of_nonzero zero surv) ha hr hg' hz
    (bandRate_pos hc) hB (by norm_num)

theorem canonical_bands_upper.{v} (K : ℝ≥0 → Kernel FM FM) {γ k C A R : ℝ}
    (sol : canonicalData.{v} K γ) (zero : K 1 0 = Measure.dirac 0) (me : MeasurableSet unitEvent)
    (bands : positiveBands (K 1) k γ C) (surv : positiveSurvival (K 1) A R)
    (ha : 0 ≤ A) (hr : 0 < R) (hc : 0 ≤ C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ μ : FM,
      (∫ ν, unitEvent.indicator (fun _ => (1 : ℝ)) ν ∂K 1 μ) ≤ B * weight μ := by
  rcases sol with ⟨hg,rfl,pair⟩ | ⟨b,hg,rfl,pair⟩
  · obtain ⟨law,ord⟩ := white_data hg pair
    exact bands_unit_upper _ (white_smooth hg law) ord zero me bands surv ha hr hc
      (le_trans (by norm_num) hg.1) hg.2
  obtain ⟨law,ord⟩ := jump_data hg pair
  exact bands_unit_upper _ (jump_smooth hg law) ord zero me bands surv ha hr hc
    ((one_div_pos.mpr (zero_lt_one.trans b.property.1)).le.trans hg.1) hg.2

end Unified.Local18
