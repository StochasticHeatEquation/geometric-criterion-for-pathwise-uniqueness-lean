import Unified.Local16.MeshLower
import Unified.Local16.LogVariation

/-! Evaluate the predictable rectangle test on both sides of jump
compensation. The left endpoint is excluded and the right endpoint included. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {s t T : ℝ≥0} {B : Set Ω} {a : Index} {P : Measure Ω} [IsProbabilityMeasure P]

def window (s t : ℝ≥0) (B : Set Ω) : ℝ≥0 × Ω → ℝ :=
  (Ioc s t ×ˢ B).indicator (fun _ => 1)

theorem window_pred (hb : MeasurableSet[F s] B) (t : ℝ≥0) :
    Measurable[F.predictable] (window s t B) := by
  have he : Ioc s t ×ˢ B = (Ioi s ×ˢ B) \ (Ioi t ×ˢ univ) := by
    ext p
    simp [and_assoc,and_comm]
  unfold window
  rw [he]
  exact measurable_const.indicator ((measurableSet_predictable_Ioi_prod hb).diff
    (measurableSet_predictable_Ioi_prod (𝓕 := F) (i := t) MeasurableSet.univ))

theorem window_jumps (D : MarkedPRM a P F) (L : ℝ≥0 → Ω → ℝ) (s : ℝ≥0)
    (ht : t ≤ T) (B : Set Ω) :
    jumpSquares D L (window s t B) T = B.indicator (windowEnergy D L s t) := by
  funext ω
  by_cases hw : ω ∈ B
  · let S := {p : Point | p.1 ∈ Ioc s t}
    have hs : MeasurableSet S := measurable_fst measurableSet_Ioc
    have hsub : S ⊆ before T := fun _ h => h.2.trans ht
    let g := fun p : Point => ENNReal.ofReal
      ((L p.1 ω - Function.leftLim (fun r => L r ω) p.1)^2)
    rw [indicator_of_mem hw]
    change _ = ∫⁻ p in S, g p ∂D.N ω
    rw [← inter_eq_self_of_subset_left hsub,← Measure.restrict_restrict hs,← lintegral_indicator hs]
    refine lintegral_congr fun p => ?_
    by_cases h : p.1 ∈ Ioc s t <;> simp only [window,indicator,S,mem_ofPred_eq,mem_prod,h,hw,
      and_true,↓reduceIte,ENNReal.ofReal_one,one_mul,ENNReal.ofReal_zero,zero_mul,g]
  · simp [jumpSquares,window,indicator,hw]

omit m in
theorem window_clock (a : Index) (R : Ω → ℝ≥0 → ℝ → ℝ) (s : ℝ≥0)
    (ht : t ≤ T) (B : Set Ω) :
    testedClock a R (window s t B) T = B.indicator (amplitudeClock a R s t) := by
  funext ω
  by_cases hw : ω ∈ B
  · have hsub : Ioc s t ⊆ Ioc 0 T := Ioc_subset_Ioc (show 0 ≤ s from bot_le) ht
    rw [indicator_of_mem hw]
    unfold amplitudeClock
    rw [← inter_eq_self_of_subset_left hsub,← Measure.restrict_restrict measurableSet_Ioc,
      ← lintegral_indicator measurableSet_Ioc]
    refine lintegral_congr fun r => ?_
    by_cases h : r ∈ Ioc s t <;> simp only [window,indicator,mem_prod,h,hw,and_true,↓reduceIte,
      ENNReal.ofReal_one,one_mul,ENNReal.ofReal_zero,zero_mul]
  · simp [testedClock,window,indicator,hw]

end Unified.Local16
