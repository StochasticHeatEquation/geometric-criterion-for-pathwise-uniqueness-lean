import Unified.MildSmoothed
import Unified.HeatLimit
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Mild
open Unified.Gaussian
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {T : ℝ≥0} {X : Paths.Process Ω}
open Unified.HeatStart Unified.MildKernel SheTheorem ProbabilityTheory
open scoped BoundedContinuousFunction
variable {J : Test → Ω → ℝ} {μ : FiniteMeasure ℝ} {r : ℝ}

def heat (f : ℝ →ᵇ ℝ) (t x : ℝ) := ∫ z, f (Real.sqrt t * z + x) ∂gaussianReal 0 1

@[simp] theorem heat_zero (f : ℝ →ᵇ ℝ) (x : ℝ) : heat f 0 x = f x := by simp [heat]

theorem heat_bound (f : ℝ →ᵇ ℝ) (t x : ℝ) : ‖heat f t x‖ ≤ ‖f‖ :=
  (norm_integral_le_of_norm_le_const (μ := gaussianReal 0 1)
    (ae_of_all _ fun z => f.norm_coe_le_norm (Real.sqrt t * z + x))).trans_eq (by simp)

theorem heat_cont (f : ℝ →ᵇ ℝ) : Continuous (Function.uncurry (heat f)) := by
  rw [continuous_iff_continuousAt]
  intro p
  refine continuousAt_of_dominated
    (F := fun p : ℝ × ℝ => fun z => f (Real.sqrt p.1 * z + p.2)) (bound := fun _ => ‖f‖)
    (.of_forall fun p => (f.continuous.comp (by fun_prop)).aestronglyMeasurable)
    (.of_forall fun _ => ae_of_all _ fun _ => f.norm_coe_le_norm _) (integrable_const _) ?_
  filter_upwards with z
  fun_prop

theorem pair_heat (μ : FiniteMeasure ℝ) (f : ℝ →ᵇ ℝ) (ht : 0 < r) :
    (∫ y, evolve μ r y * f y) = pair μ (heat f r) := by
  rw [tested_scaling μ f ht,integral_prod _ (scaledTest_integrable μ f r)]
  rfl

theorem pair_heat_cont (μ : FiniteMeasure ℝ) (f : ℝ →ᵇ ℝ) :
    Continuous (fun r => pair μ (heat f r)) := by
  rw [continuous_iff_continuousAt]
  intro r
  refine continuousAt_of_dominated (F := heat f) (bound := fun _ => ‖f‖)
    (.of_forall fun s => ((heat_cont f).comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (.of_forall fun _ => ae_of_all _ (heat_bound f _)) (integrable_const _) ?_
  filter_upwards with x
  exact ((heat_cont f).comp (continuous_id.prodMk continuous_const)).continuousAt

def backward (T : ℝ≥0) (r : ℝ) (f : ℝ →ᵇ ℝ) : Test :=
  onTime T (fun s => heat f (r-s))

theorem backward_bound (T : ℝ≥0) (r : ℝ) (f : ℝ →ᵇ ℝ) (z : ℝ≥0 × ℝ) :
    ‖backward T r f z‖ ≤ ‖f‖ := by
  by_cases hz : z.1 ∈ Ioc 0 T
  · simpa [backward,onTime,hz] using heat_bound f (r-z.1) z.2
  · simp [backward,onTime,hz]

theorem backward_good (T : ℝ≥0) (r : ℝ) (f : ℝ →ᵇ ℝ) : Good (backward T r f) := by
  refine ⟨?_,_,backward_bound T r f⟩
  have he : backward T r f = (Prod.fst ⁻¹' Ioc 0 T).indicator
      (fun z : ℝ≥0 × ℝ => heat f (r-z.1) z.2) := by
    ext z
    by_cases hz : z.1 ∈ Ioc 0 T <;> simp [backward,onTime,hz]
  rw [he]
  exact ((heat_cont f).measurable.comp ((measurable_const.sub
    (NNReal.continuous_coe.measurable.comp measurable_fst)).prodMk measurable_snd)).indicator
    (measurable_fst measurableSet_Ioc)


theorem evolve_bounded (μ : FiniteMeasure ℝ) (hr : 0 < r) :
    Continuous (evolve μ r) ∧ ∃ B, ∀ y, ‖evolve μ r y‖ ≤ B := by
  constructor
  · apply continuous_iff_continuousAt.mpr
    intro y
    exact (joint_continuous μ hr y).comp (continuousAt_const.prodMk_nhds continuousAt_id)
  · exact ⟨_,fun y => Clock.pairing_bound (g := fun x => heatKernel r (y-x))
      (fun x => by rw [Real.norm_of_nonneg (heatKernel_nonneg _ _)]; exact heatKernel_le_at_zero hr _) μ⟩

theorem kernel_family (h : (T:ℝ) < r) :
    (∃ C : ℝ, ∀ y z, ‖onTime T (φ r y) z‖ ≤ C) ∧
    ∀ z, Continuous (fun y => onTime T (φ r y) z) := by
  constructor
  · obtain ⟨B,hB,hb⟩ := bounds h 0
    refine ⟨B,fun y z => ?_⟩
    by_cases hz : z.1 ∈ Ioc 0 T
    · rw [onTime,indicator_of_mem hz,Real.norm_eq_abs]
      simpa only [φ,zero_sub,neg_sub] using (hb _ (time_mem hz.2) (z.2-y)).1
    · simpa [onTime,hz] using hB
  · intro z
    by_cases hz : z.1 ∈ Ioc 0 T
    · simp only [onTime,indicator_of_mem hz,φ]
      exact (continuous_heatKernel (sub_pos.mpr (lt_of_le_of_lt
        (NNReal.coe_le_coe.mpr hz.2) h))).comp (continuous_id.sub continuous_const)
    · simp [onTime,hz]; exact continuous_const

theorem backward_eq (h : (T:ℝ) < r) (f : ℝ →ᵇ ℝ) :
    backward T r f = fun z => ∫ y, onTime T (φ r y) z * f y := by
  ext z
  by_cases hz : z.1 ∈ Ioc 0 T
  · simp only [backward,onTime,indicator_of_mem hz,φ]
    exact (kernel_scaling f (sub_pos.mpr ((NNReal.coe_le_coe.mpr hz.2).trans_lt h)) z.2).symm
  · simp [backward,onTime,hz]

theorem backward_tendsto (T : ℝ≥0) (f : ℝ →ᵇ ℝ) (z : ℝ≥0 × ℝ) :
    Continuous (fun r => backward T r f z) := by
  by_cases hz : z.1 ∈ Ioc 0 T
  · simp only [backward,onTime,indicator_of_mem hz]
    exact (heat_cont f).comp ((continuous_id.sub continuous_const).prodMk continuous_const)
  · simp [backward,onTime,hz]; exact continuous_const
end Unified.Mild
