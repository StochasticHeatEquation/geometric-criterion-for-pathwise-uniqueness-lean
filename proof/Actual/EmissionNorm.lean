import Actual.Encode
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEClosed.Actual.PathSpace
open Limit

open SheTheorem
variable {d : ℝ} {p : ℝ≥0∞}

theorem heat_lp (μ : FiniteMeasure ℝ) (hd : 0 < d) (T : ℝ≥0) (hp : p = 1 ∨ p = 2) :
    MemLp (fun z : Plane => HeatStart.evolve μ (z.1+d) z.2) p (Clock.spaceTime T) := by
  have hm : Measurable (fun z : Plane => HeatStart.evolve μ (z.1+d) z.2) :=
    Absorption.joint_heat.comp (f:=fun z : Plane => (μ,z.1+d,z.2)) (by fun_prop)
  have hi : Integrable (fun z : Plane => HeatStart.evolve μ (z.1+d) z.2) (Clock.spaceTime T) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_,?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact HeatStart.integrable μ (add_pos ht.1 hd)
    apply (integrable_const (μ.toMeasure.real univ)).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simp only [Real.norm_of_nonneg (HeatStart.nonneg _ _ _),HeatStart.mass _ (add_pos ht.1 hd)]
  rcases hp with rfl|rfl
  · exact memLp_one_iff_integrable.mpr hi
  obtain ⟨B,hB⟩ := (evolve_bounded μ hd).2
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  apply (hi.norm.mul_const B).mono' (hm.norm.pow_const _).aestronglyMeasurable
  have ht : ∀ᵐ z ∂Clock.spaceTime T, z.1 ∈ Ioc (0:ℝ) (T:ℝ) :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [ht] with z hz
  rw [Real.norm_of_nonneg (sq_nonneg _),pow_two]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [Real.norm_of_nonneg (HeatStart.nonneg _ _ _),← HeatStart.semigroup μ hz.1 hd]
  refine (integral_mono_of_nonneg (ae_of_all _ fun y =>
    mul_nonneg (heatKernel_nonneg _ _) (HeatStart.nonneg μ d y))
      ((integrable_heatKernel_sub hz.1 z.2).mul_const B)
      (ae_of_all _ fun y => mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans (hB y)) (heatKernel_nonneg _ _))).trans_eq ?_
  rw [integral_mul_const,integral_heatKernel_sub hz.1,one_mul]

theorem point_lp (s T : ℝ≥0) (y : ℝ) (hp : p = 1 ∨ p = 2) :
    MemLp (fun z : Plane => heatKernel (z.1-s) (z.2-y)) p (Clock.spaceTime T) := by
  have hm : Measurable (fun z : Plane => heatKernel (z.1-s) (z.2-y)) := by
    unfold heatKernel
    apply Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) _ measurable_const
    fun_prop
  rcases hp with rfl|rfl
  · apply memLp_one_iff_integrable.mpr
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_,?_⟩
    · filter_upwards with t
      by_cases h : (s:ℝ) < t
      · have he (x : ℝ) : heatKernel (t-s) (x-y) = heatKernel (t-s) (y-x) := by
          rw [← neg_sub y x,heatKernel_neg]
        simp_rw [he]
        exact integrable_heatKernel_sub (sub_pos.mpr h) _
      simp [heatKernel,mt sub_pos.mp h]
    apply (integrable_const (1:ℝ)).mono'
      (hm.stronglyMeasurable.norm.integral_prod_right').aestronglyMeasurable
    filter_upwards with t
    by_cases h : (s:ℝ) < t
    · have he (x : ℝ) : heatKernel (t-s) (x-y) = heatKernel (t-s) (y-x) := by
        rw [← neg_sub y x,heatKernel_neg]
      simp only [he,Real.norm_of_nonneg (heatKernel_nonneg _ _),
        integral_heatKernel_sub (sub_pos.mpr h),norm_one,le_refl]
    simp [heatKernel,mt sub_pos.mp h]
  have hs : Clock.spaceTime T ≤ (volume : Measure Plane) := by
    rw [on_strip]
    exact Measure.restrict_le_self
  apply ((Lp.memLp (Conv.atom (T+1) s y)).mono_measure hs).of_le hm.aestronglyMeasurable
  have ht : ∀ᵐ z ∂Clock.spaceTime T, z.1 ∈ Ioc (0:ℝ) (T:ℝ) :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [ht,ae_mono hs (Conv.atom_ae (T+1) s y)] with z hz he
  have h : z.1 < ((T+1:ℝ≥0):ℝ) := by push_cast; linarith [hz.2]
  by_cases ht : (s:ℝ) < z.1
  · rw [he,ite_eq_left (And.intro ht h),← neg_sub y z.2,heatKernel_neg]
  simp [heatKernel,mt sub_pos.mp ht]

end SHEClosed.Actual.PathSpace
