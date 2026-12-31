import Unified.Theory01.PowerScalar

open MeasureTheory Set Filter SheTheorem Unified.Absorption
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Theory01.PowerHeat

variable {α c R h t r A B d : ℝ} {v w g f : Field} {μ : Start}

/-- A nonnegative spatial source whose integrable singularity is
allowed to reach r^(-1/2) at the initial time. -/
structure Source (α h A : ℝ) (g : Field) : Prop where
  meas : Measurable (Function.uncurry g)
  pos : ∀ r y, 0 ≤ g r y
  space : ∀ r ∈ Ioc 0 h, Integrable (g r)
  mass : ∀ r ∈ Ioc 0 h, (∫ y, g r y) ≤ A * weight α r
  point : ∀ r ∈ Ioc 0 h, ∀ y, Real.sqrt r * g r y ≤ A * weight α r

theorem Source.sectionMeas (p : Source α h A g) (r : ℝ) : Measurable (g r) :=
  p.meas.comp (measurable_const.prodMk measurable_id)

theorem Source.inner (p : Source α h A g) (ht : t ≤ h) (x : ℝ) (hr : r ∈ Ioo 0 t) :
    Integrable (fun y => heatKernel (t-r) (x-y) * g r y) := by
  have hp := sub_pos.mpr hr.2
  refine ((p.space r ⟨hr.1,hr.2.le.trans ht⟩).const_mul (heatKernel (t-r) 0)).mono_nonneg
    (((continuous_heatKernel hp).measurable.comp (measurable_const.sub measurable_id)).mul
      (p.sectionMeas r)).aestronglyMeasurable ?_ ?_
  · exact ae_of_all _ fun y => mul_nonneg (heatKernel_nonneg _ _) (p.pos r y)
  · exact ae_of_all _ fun y => mul_le_mul_of_nonneg_right (heatKernel_le_at_zero hp _) (p.pos r y)

theorem sqrt_double (hr : 0 < r) (ht : t ≤ 2*r) :
    Real.sqrt t ≤ 2 * Real.sqrt r := by
  rw [← Real.sqrt_sq (show (0:ℝ) ≤ 2 by norm_num), ← Real.sqrt_mul (sq_nonneg (2:ℝ))]
  exact Real.sqrt_le_sqrt (by nlinarith)

/-- Early times use the spatial L¹ norm. Late times use unit heat mass,
so no singular factor at r = t is needed. -/
theorem Source.smooth (p : Source α h A g) (ht : t ≤ h) (x : ℝ) (hr : r ∈ Ioo 0 t) :
    Real.sqrt t * smoothed g t x r ≤ 2 * (A * weight α r) := by
  have hp := sub_pos.mpr hr.2
  have q : r ∈ Ioc 0 h := ⟨hr.1,hr.2.le.trans ht⟩
  have go := smoothed_nonneg p.pos t x r
  rcases le_total r (t-r) with e|e
  · refine (mul_le_mul_of_nonneg_right (sqrt_double hp (show t ≤ 2*(t-r) by linarith)) go).trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
    unfold smoothed
    rw [← integral_const_mul]
    refine (integral_mono ((p.inner ht x hr).const_mul _) (p.space r q) ?_).trans (p.mass r q)
    intro y
    dsimp only
    rw [← mul_assoc]
    exact mul_le_of_le_one_left (p.pos r y) (kernel_peak hp _)
  · refine (mul_le_mul_of_nonneg_right
      (sqrt_double hr.1 (show t ≤ 2*r by linarith)) go).trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
    unfold smoothed
    rw [← integral_const_mul]
    refine (integral_mono ((p.inner ht x hr).const_mul _)
      ((integrable_heatKernel_sub hp x).mul_const (A * weight α r)) ?_).trans_eq ?_
    · intro y
      dsimp only
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (p.point r q y) (heatKernel_nonneg _ _)
    rw [integral_mul_const, integral_heatKernel_sub hp, one_mul]

theorem Source.outer (p : Source α h A g) (hu : α ≤ 2)
    (ht : t ∈ Ioc 0 h) (x : ℝ) :
    IntegrableOn (smoothed g t x) (Ioo 0 t) := by
  have e : Measurable (smoothed g t x) := (smoothed_measurable p.meas t).comp
    (f:=fun r => (x,r)) (measurable_const.prodMk measurable_id)
  have hb : IntegrableOn (fun r => (2 * (A * weight α r)) / Real.sqrt t) (Ioo 0 t) :=
    (((weight_int hu ht.1).const_mul A).const_mul 2).div_const _
  apply hb.mono_nonneg e.aestronglyMeasurable (ae_of_all _ (smoothed_nonneg p.pos t x))
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  rw [le_div_iff₀ (Real.sqrt_pos.mpr ht.1), mul_comm]
  exact p.smooth ht.2 x hr

theorem Source.space_mass (p : Source α h A g) (ht : t ≤ h) (hr : r ∈ Ioo 0 t) :
    Integrable (fun x => smoothed g t x r) ∧ (∫ x, smoothed g t x r) = ∫ y, g r y :=
  smooth_mass (p.sectionMeas r) (p.space r ⟨hr.1,hr.2.le.trans ht⟩)
    (p.pos r) (sub_pos.mpr hr.2)

/-- The clock is estimated before multiplication by c. -/
theorem Source.clock (p : Source α h A g) (hu : α ≤ 2) (ht : t ∈ Ioc 0 h) :
    IntegrableOn (fun r => ∫ y, g r y) (Ioo 0 t) ∧
    (∫ r in Ioo 0 t, ∫ y, g r y) ≤ A * (t ^ beta α / beta α) := by
  have e : ∀ᵐ r ∂volume.restrict (Ioo 0 t), (∫ y, g r y) ≤ A * weight α r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact p.mass r ⟨hr.1,hr.2.le.trans ht.2⟩
  have b := (weight_int hu ht.1).const_mul A
  have hi : IntegrableOn (fun r => ∫ y, g r y) (Ioo 0 t) :=
    b.mono_nonneg p.meas.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      (ae_of_all _ fun r => integral_nonneg (p.pos r)) e
  refine ⟨hi, (integral_mono_ae hi b e).trans_eq ?_⟩
  rw [integral_const_mul, weight_mass hu ht.1]

theorem Source.swap (p : Source α h A g) (hu : α ≤ 2) (ht : t ∈ Ioc 0 h) :
    Integrable (loss g t) ∧ (∫ x, loss g t x) = ∫ r in Ioo 0 t, ∫ y, g r y := by
  have hp : Integrable (Function.uncurry (smoothed g t))
      (volume.prod (volume.restrict (Ioo 0 t))) := by
    apply (integrable_prod_iff' (smoothed_measurable p.meas t).aestronglyMeasurable).mpr
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr using (p.space_mass ht.2 hr).1
    · simp only [Function.uncurry_apply_pair, Real.norm_of_nonneg (smoothed_nonneg p.pos _ _ _)]
      refine (p.clock hu ht).1.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr using (p.space_mass ht.2 hr).2.symm
  refine ⟨hp.integral_prod_left,?_⟩
  unfold loss
  rw [integral_integral_swap hp]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr using (p.space_mass ht.2 hr).2

theorem Source.loss_nonneg (p : Source α h A g) (t x : ℝ) : 0 ≤ loss g t x :=
  integral_nonneg (smoothed_nonneg p.pos t x)

theorem Source.bound (p : Source α h A g) (hu : α ≤ 2)
    (ht : t ∈ Ioc 0 h) (x : ℝ) :
    (∫ y, loss g t y) + Real.sqrt t * loss g t x ≤ 3 * A * (t ^ beta α / beta α) := by
  have b := ((weight_int hu ht.1).const_mul A).const_mul 2
  have e : Real.sqrt t * loss g t x ≤ 2 * (A * (t ^ beta α / beta α)) := by
    unfold loss
    rw [← integral_const_mul]
    refine (integral_mono_ae ((p.outer hu ht x).const_mul _) b ?_).trans_eq ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr using p.smooth ht.2 x hr
    rw [integral_const_mul, integral_const_mul, weight_mass hu ht.1]
  rw [(p.swap hu ht).2]
  linarith [(p.clock hu ht).2]

end Unified.Theory01.PowerHeat
