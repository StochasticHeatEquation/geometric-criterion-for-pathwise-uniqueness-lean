import Unified.Duhamel
import Unified.Theory01.PowerLocal

open MeasureTheory Set Filter SheTheorem Unified.Absorption
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Theory01.PowerHeat

variable {α c R h t r A B d : ℝ} {v w g f : Field} {μ : Start}

variable {a : ℝ}

def shift (a : ℝ) (v : Field) : Field := fun t x => v (a+t) x

theorem kernel_mul {f : ℝ → ℝ} (hf : Integrable f) (ht : 0 < t) (x : ℝ) :
    Integrable (fun y => heatKernel t (x-y) * f y) :=
  hf.bdd_mul ((continuous_heatKernel ht).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    (ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg (heatKernel_nonneg _ _)]
      exact heatKernel_le_at_zero ht _)

theorem Source.early (p : Source α h A g) (hu : α ≤ 2) (ha : a ∈ Ioc 0 h)
    (ht : 0 < t) (x : ℝ) :
    (∫ y, heatKernel t (x-y) * loss g a y) = ∫ r in Ioo 0 a, smoothed g (a+t) x r := by
  have hi : Integrable (fun z : ℝ × ℝ => heatKernel t (x-z.1) * smoothed g a z.1 z.2)
      (volume.prod (volume.restrict (Ioo 0 a))) := by
    have m : Measurable (fun z : ℝ × ℝ => heatKernel t (x-z.1) * smoothed g a z.1 z.2) := ((continuous_heatKernel ht).measurable.comp
      (measurable_const.sub measurable_fst)).mul (smoothed_measurable p.meas a)
    apply (integrable_prod_iff m.aestronglyMeasurable).mpr
    constructor
    · exact ae_of_all _ fun y => (p.outer hu ha y).const_mul (heatKernel t (x-y))
    · refine (kernel_mul (p.swap hu ha).1 ht x).congr ?_
      refine ae_of_all _ fun y => ?_
      dsimp only [loss]
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun r => (Real.norm_of_nonneg
        (mul_nonneg (heatKernel_nonneg _ _) (smoothed_nonneg p.pos a y r))).symm
  unfold loss
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap (f := fun y r => heatKernel t (x-y) * smoothed g a y r) hi]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  have b (y : ℝ) : ‖g r y‖ ≤ A * weight α r / Real.sqrt r := by
    rw [Real.norm_of_nonneg (p.pos r y),le_div_iff₀ (Real.sqrt_pos.2 hr.1),mul_comm]
    exact p.point r ⟨hr.1,hr.2.le.trans ha.2⟩ y
  have e := smooth_semigroup ht (sub_pos.mpr hr.2) (p.sectionMeas r) b x
  rw [show t + (a-r) = a+t-r by ring] at e
  exact e

theorem split_time {f : ℝ → ℝ} (ha : 0 < a) (ht : 0 < t)
    (hi : IntegrableOn f (Ioo 0 (a+t))) :
    (∫ r in Ioo 0 (a+t), f r) =
      (∫ r in Ioo 0 a, f r) + ∫ r in Ioo 0 t, f (a+r) := by
  have i : IntegrableOn f (Ioc 0 (a+t)) := by
    unfold IntegrableOn
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact hi
  have ia : IntervalIntegrable f volume 0 a :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).mpr
      (i.mono_set (Ioc_subset_Ioc le_rfl (by linarith)))
  have it : IntervalIntegrable f volume a (a+t) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : a ≤ a+t)).mpr
      (i.mono_set (Ioc_subset_Ioc ha.le le_rfl))
  rw [← integral_Ioc_eq_integral_Ioo,← integral_Ioc_eq_integral_Ioo,
    ← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le (add_pos ha ht).le,
    ← intervalIntegral.integral_of_le ha.le,← intervalIntegral.integral_of_le ht.le,
    intervalIntegral.integral_comp_add_left f a,add_zero,
    intervalIntegral.integral_add_adjacent_intervals ia it]

theorem Source.split (p : Source α h A g) (hu : α ≤ 2) (ha : 0 < a)
    (ht : 0 < t) (e : a+t ≤ h) (x : ℝ) :
    loss g (a+t) x = (∫ y, heatKernel t (x-y) * loss g a y) + loss (shift a g) t x := by
  rw [p.early hu ⟨ha,by linarith⟩ ht x]
  unfold loss
  rw [split_time ha ht (p.outer hu ⟨add_pos ha ht,e⟩ x)]
  simp only [smoothed,shift,add_sub_add_left_eq_sub]


end Unified.Theory01.PowerHeat
