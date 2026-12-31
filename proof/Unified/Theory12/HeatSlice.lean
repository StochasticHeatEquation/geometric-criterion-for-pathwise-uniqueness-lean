import Unified.Theory12.ReadSpace
import Unified.HeatStart

noncomputable section
open MeasureTheory Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {a : Stable.Index}

variable {W : WhiteNoise P F}

variable {T ξ γ t : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    {u : ℝ≥0 → Ω → ℝ → ℝ}

def heatAverage (μ : Measure ℝ) (t : ℝ) (g : ℝ →ᵇ ℝ) :=
  ∫ y, ∫ x, heatKernel t (x-y) * g x ∂volume ∂μ

theorem start_average (ht : 0 < t) (g : ℝ →ᵇ ℝ) :
    Integrable (fun x => lineStart μ (t,x) * g x) ∧
    (∫ x, lineStart μ (t,x) * g x) = heatAverage μ t g := by
  have ha := (HeatStart.product_integrable (⟨μ,inferInstance⟩ : FiniteMeasure ℝ) ht).mul_bdd
    (g.continuous.measurable.comp measurable_fst).aestronglyMeasurable
    (ae_of_all _ fun p => g.norm_coe_le_norm p.1)
  have hh : Integrable (fun p : ℝ × ℝ => heatKernel t (p.1-p.2) * g p.1) (volume.prod μ) := ha
  unfold heatAverage lineStart
  simp_rw [← integral_mul_const]
  exact ⟨hh.integral_prod_left,integral_integral_swap hh⟩

omit m in
theorem ray_formula (ht : t ∈ Set.Ioo 0 T) (ξ γ : ℝ) (u : ℝ≥0 → Ω → ℝ → ℝ)
    (z : ℝ × Ω × ℝ) (x : ℝ) :
    ray T ξ γ u (t,x) z =
      (if z.1 < t then heatKernel (t-z.1) (x-z.2.2) else 0) * burn T ξ γ u z := by
  by_cases hz : z.1 ∈ Set.Ioo 0 T
  · by_cases ha : z.1 < t
    · have hs : (t,x) + (-z.1,(0:ℝ)) ∈ slab T :=
        ⟨⟨by change 0 < t + -z.1; linarith,by change t + -z.1 < T; linarith [ht.2,hz.1]⟩,
          Set.mem_univ _⟩
      simp only [ray,freeImpulse,Set.indicator_of_mem hs,Prod.fst_add,Prod.snd_add,
        add_zero,ite_eq_left ha,sub_eq_add_neg]
    · have hs : (t,x) + (-z.1,(0:ℝ)) ∉ slab T :=
        fun h => ha (by have hh : 0 < t + -z.1 := h.1.1; linarith)
      simp only [ray,freeImpulse,Set.indicator_of_notMem hs,ite_eq_right ha]
  · simp only [ray,burn_confined T ξ γ _ z hz,mul_zero]

omit m in
theorem ray_average (ht : t ∈ Set.Ioo 0 T) (ξ γ : ℝ) (u : ℝ≥0 → Ω → ℝ → ℝ)
    (g : ℝ →ᵇ ℝ) (z : ℝ × Ω × ℝ) :
    Integrable (fun x => g x * ray T ξ γ u (t,x) z) ∧
    (∫ x, ‖g x * ray T ξ γ u (t,x) z‖) ≤ ‖g‖ * ‖burn T ξ γ u z‖ ∧
    (∫ x, g x * ray T ξ γ u (t,x) z) = weightedBurn (lineTest t g) T ξ γ u z := by
  simp only [ray_formula ht,weightedBurn,lineTest]
  by_cases hs : z.1 < t
  · simp only [ite_eq_left hs]
    have hk := heat_integrable (sub_pos.mpr hs) z.2.2
    have hh := hk.mul_bdd g.continuous.aestronglyMeasurable (ae_of_all _ g.norm_coe_le_norm)
    simp_rw [← mul_assoc, mul_comm (g _) (heatKernel _ _)]
    refine ⟨hh.mul_const _,?_,integral_mul_const _ _⟩
    simp only [norm_mul,Real.norm_of_nonneg (heatKernel_nonneg _ _),integral_mul_const]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    refine (integral_mono (hk.mul_bdd g.continuous.norm.aestronglyMeasurable
      (ae_of_all _ fun x => by simpa using g.norm_coe_le_norm x)) (hk.mul_const ‖g‖)
      (fun x => mul_le_mul_of_nonneg_left (g.norm_coe_le_norm x) (heatKernel_nonneg _ _))).trans ?_
    rw [integral_mul_const,heat_mass (sub_pos.mpr hs),one_mul]
  · simp [hs]
    positivity

end Unified.Theory12
