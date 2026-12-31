import Unified.Theory05.HilbertWindow
import Unified.Theory05.ShiftControl
import Unified.ConvMild

noncomputable section
namespace Theory05.Walsh.Shift
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified Unified.Conv
open scoped NNReal ENNReal
namespace Convolution

variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω} {F : Filtration ℝ≥0 m}
  {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω}
  {A : ℝ → ℝ} {γ N : ℝ} {δ T : ℝ≥0}

def force (A : ℝ → ℝ) (u : Paths.Field Ω) (N : ℝ) (δ T : ℝ≥0) (ω : Ω)
    (q : ℝ × ℝ) : ℝ :=
  if q.1 ∈ Ioc (0:ℝ) T ∧ (u q.1.toNNReal ω q.2 : ℝ) ≤ N
  then A q.2 * (u q.1.toNNReal ω q.2 : ℝ) / (δ:ℝ) else 0

theorem force_meas (ha : Measurable A) (hu : Paths.PredictableField F.predictable u)
    (N : ℝ) (δ T : ℝ≥0) (ω : Ω) : Measurable (force A u N δ T ω) := by
  have hm : Measurable (fun q : ℝ × ℝ => (u q.1.toNNReal ω q.2 : ℝ)) := by
    simpa [Clock.power] using (Clock.measurable_power hu 1 ω).ennreal_toReal
  exact Measurable.ite ((measurableSet_Ioc.preimage measurable_fst).inter
    (measurableSet_le hm measurable_const)) (((ha.comp measurable_snd).mul hm).div_const _)
    measurable_const

theorem force_mem (ha : Continuous A) (hs : HasCompactSupport A)
    (hu : Paths.PredictableField F.predictable u) (N : ℝ) (δ : ℝ≥0) {ω : Ω}
    (hf : MemLp (field T u ω) 2 volume) : MemLp (force A u N δ T ω) 2 volume := by
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuous ha
  apply (hf.const_mul (C / (δ:ℝ))).mono (force_meas ha.measurable hu N δ T ω).aestronglyMeasurable
  filter_upwards with q
  unfold force
  split
  · rename_i h
    rw [field,indicator_of_mem (show q ∈ Prod.fst ⁻¹' Ioc (0:ℝ) (T:ℝ) from h.1),
      mul_div_right_comm, norm_mul,norm_mul,norm_div,norm_div]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      ((hC _).trans (le_abs_self _)) (norm_nonneg _)) (norm_nonneg _)
  rw [norm_zero]
  exact norm_nonneg _

end Convolution
end Theory05.Walsh.Shift
