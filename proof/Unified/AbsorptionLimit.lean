import Unified.HeatLimit
import Unified.Absorption
import Mathlib.Analysis.MeanInequalitiesPow

/-! Mass and weak initial trace conditional on the undamped mild identity.
No integrability or small-time estimates enter as assumptions on the flow. -/

noncomputable section
open MeasureTheory SheTheorem Filter Set
open scoped Topology BoundedContinuousFunction
namespace Unified.Absorption

variable {n ξ γ t c : ℝ} {A : Set ℝ}

theorem cutoff_bounds (A : Set ℝ) (hn : 0 ≤ n) (hξ : 0 ≤ ξ)
    (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (y r : ℝ) :
    cutoff A n ξ γ y r ∈ Icc 0 ((Icc (-n) n).indicator (fun _ ↦ n ^ γ) y) := by
  have hb := le_min (le_max_left (0 : ℝ) r) hn
  by_cases hy : y ∈ Icc (-n) n ∩ A
  · rw [cutoff, indicator_of_mem hy, indicator_of_mem hy.1]
    exact ⟨sub_nonneg.mpr (Real.rpow_le_rpow hξ (le_add_of_nonneg_left hb) hγ),
      sub_le_iff_le_add.mpr ((Real.rpow_add_le_add_rpow hb hξ hγ hγ').trans
        (add_le_add_left (Real.rpow_le_rpow hb (min_le_right _ _) hγ) _))⟩
  · rw [cutoff, indicator_of_notMem hy]
    exact ⟨le_rfl, indicator_nonneg (fun _ _ ↦ Real.rpow_nonneg hn _) _⟩

theorem box_integrable (n γ : ℝ) :
    Integrable ((Icc (-n) n).indicator (fun _ ↦ n ^ γ)) :=
  (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp))

theorem box_mass (hn : 0 ≤ n) (γ : ℝ) :
    (∫ y, (Icc (-n) n).indicator (fun _ ↦ n ^ γ) y) = 2 * n * n ^ γ := by
  rw [integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc,
    smul_eq_mul, sub_neg_eq_add, ← two_mul, max_eq_left (by positivity)]

theorem dominated_mass {f g : ℝ → ℝ} (hf : Measurable f) (hg : Integrable g)
    (h : ∀ y, f y ∈ Icc 0 (g y)) {B : ℝ} (hB : (∫ y, g y) = B) :
    Integrable f ∧ (∫ y, f y) ≤ B := by
  have hu := hg.mono_nonneg hf.aestronglyMeasurable
    (ae_of_all _ fun y ↦ (h y).1) (ae_of_all _ fun y ↦ (h y).2)
  exact ⟨hu, (integral_mono hu hg (fun y ↦ (h y).2)).trans_eq hB⟩

theorem cutoff_mass (hA : MeasurableSet A) (hn : 0 ≤ n) (hξ : 0 ≤ ξ)
    (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) {v : ℝ → ℝ} (hv : Measurable v) :
    Integrable (fun y ↦ cutoff A n ξ γ y (v y)) ∧
    (∫ y, cutoff A n ξ γ y (v y)) ≤ 2 * n * n ^ γ := by
  refine dominated_mass ?_ (box_integrable n γ) (fun y ↦ cutoff_bounds A hn hξ hγ hγ' y (v y))
    (box_mass hn γ)
  apply (measurable_cutoff hA n ξ γ).comp (f := fun y ↦ (y,v y))
  exact measurable_id.prodMk hv

/-- Spatial Fubini step at a positive lag. -/
theorem smooth_mass {g : ℝ → ℝ} (hg : Measurable g) (hi : Integrable g)
    (h0 : ∀ y, 0 ≤ g y) (ht : 0 < t) :
    Integrable (fun x ↦ ∫ y, heatKernel t (x-y) * g y) ∧
    (∫ x, ∫ y, heatKernel t (x-y) * g y) = ∫ y, g y := by
  have hsym (x y : ℝ) : heatKernel t (x-y) = heatKernel t (y-x) := by
    rw [← neg_sub y x, heatKernel_neg]
  have he (y : ℝ) : (∫ x, heatKernel t (x-y) * g y) = g y := by
    simp_rw [← hsym y]
    rw [integral_mul_const, integral_heatKernel_sub ht, one_mul]
  have hp : Integrable (fun p : ℝ × ℝ ↦ heatKernel t (p.1-p.2) * g p.2)
      (volume.prod volume) := by
    have hm : Measurable (fun p : ℝ × ℝ ↦ heatKernel t (p.1-p.2) * g p.2) :=
      ((continuous_heatKernel ht).measurable.comp (measurable_fst.sub measurable_snd)).mul
        (hg.comp measurable_snd)
    apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
    constructor
    · filter_upwards with y
      simpa only [hsym y] using (integrable_heatKernel_sub ht y).mul_const (g y)
    · simpa only [Real.norm_of_nonneg (mul_nonneg (heatKernel_nonneg _ _) (h0 _)), he] using hi
  refine ⟨hp.integral_prod_left, ?_⟩
  rw [integral_integral_swap (f := fun x y ↦ heatKernel t (x-y) * g y) hp]
  simp_rw [he]

/-- The spatial integral before time integration. -/
def smoothed (b : ℝ → ℝ → ℝ) (t x r : ℝ) := ∫ y, heatKernel (t-r) (x-y) * b r y

theorem smoothed_measurable {b : ℝ → ℝ → ℝ} (hb : Measurable (Function.uncurry b)) (t : ℝ) :
    Measurable (Function.uncurry (smoothed b t)) := by
  have hk : Measurable (fun p : (ℝ × ℝ) × ℝ ↦ heatKernel (t - p.1.2) (p.1.1 - p.2)) := by
    unfold heatKernel
    apply Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) _ measurable_const
    fun_prop
  have hg : Measurable (fun p : (ℝ × ℝ) × ℝ ↦ b p.1.2 p.2) :=
    hb.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  exact ((hk.mul hg).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

theorem smoothed_nonneg {b : ℝ → ℝ → ℝ} (h0 : ∀ r y, 0 ≤ b r y) (t x r : ℝ) :
    0 ≤ smoothed b t x r :=
  integral_nonneg fun y ↦ mul_nonneg (heatKernel_nonneg _ _) (h0 r y)

/-- Fubini for a measurable time family of nonnegative spatial slices. -/
theorem time_mass {F : ℝ → ℝ → ℝ} {B : ℝ} (ht : 0 < t)
    (hm : Measurable (Function.uncurry F)) (h0 : ∀ x r, 0 ≤ F x r)
    (hs : ∀ r ∈ Ioo 0 t, Integrable (fun x ↦ F x r) ∧ (∫ x, F x r) ≤ B) :
    Integrable (fun x ↦ ∫ r in Ioo 0 t, F x r) ∧
    (∫ x, ∫ r in Ioo 0 t, F x r) ≤ t * B := by
  have hle : ∀ᵐ r ∂volume.restrict (Ioo 0 t), (∫ x, F x r) ≤ B := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr using (hs r hr).2
  have hb : IntegrableOn (fun _ ↦ B) (Ioo 0 t) := integrableOn_const (by simp)
  have hi : IntegrableOn (fun r ↦ ∫ x, F x r) (Ioo 0 t) := by
    refine hb.mono_nonneg ?_ (ae_of_all _ fun r ↦ integral_nonneg (fun x ↦ h0 x r)) hle
    exact hm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
  have hp : Integrable (Function.uncurry F) (volume.prod (volume.restrict (Ioo 0 t))) := by
    apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr using (hs r hr).1
    · simpa only [IntegrableOn, Function.uncurry_apply_pair, Real.norm_of_nonneg (h0 _ _)] using hi
  refine ⟨hp.integral_prod_left, ?_⟩
  rw [integral_integral_swap hp]
  apply (integral_mono_ae hi hb hle).trans_eq
  rw [setIntegral_const, Real.volume_real_Ioo, sub_zero, max_eq_left ht.le, smul_eq_mul]

def loss (b : ℝ → ℝ → ℝ) (t x : ℝ) := ∫ r in Ioo 0 t, smoothed b t x r

theorem loss_mass {b : ℝ → ℝ → ℝ} {B : ℝ} (ht : 0 < t)
    (hm : Measurable (Function.uncurry b)) (h0 : ∀ r y, 0 ≤ b r y)
    (hs : ∀ r, Integrable (b r) ∧ (∫ y, b r y) ≤ B) :
    Integrable (loss b t) ∧ (∫ x, loss b t x) ≤ t * B := by
  refine time_mass ht (smoothed_measurable hm t) (smoothed_nonneg h0 t) ?_
  intro r hr
  have hrm : Measurable (b r) := hm.comp (measurable_const.prodMk measurable_id)
  have h := smooth_mass hrm (hs r).1 (h0 r) (sub_pos.mpr hr.2)
  exact ⟨h.1, h.2.trans_le (hs r).2⟩

theorem bounded_convolution_integrable {b : ℝ → ℝ → ℝ} {B : ℝ}
    (hb : Measurable (Function.uncurry b)) (h0 : ∀ r y, 0 ≤ b r y)
    (hbnd : ∀ r y, ‖b r y‖ ≤ B) (t x : ℝ) :
    (∀ r ∈ Ioo 0 t, Integrable (fun y ↦ heatKernel (t-r) (x-y) * b r y)) ∧
    IntegrableOn (smoothed b t x) (Ioo 0 t) := by
  have hi (r : ℝ) (hr : r ∈ Ioo 0 t) :
      Integrable (fun y ↦ heatKernel (t-r) (x-y) * b r y) := by
    have hrm : Measurable (b r) := hb.comp (measurable_const.prodMk measurable_id)
    exact (integrable_heatKernel_sub (sub_pos.mpr hr.2) x).mul_bdd
      hrm.aestronglyMeasurable (ae_of_all _ (hbnd r))
  refine ⟨hi, ?_⟩
  have hm : Measurable (smoothed b t x) :=
    (smoothed_measurable hb t).comp (f := fun r ↦ (x,r)) (measurable_const.prodMk measurable_id)
  have hB : IntegrableOn (fun _ ↦ B) (Ioo 0 t) := integrableOn_const (by simp)
  refine hB.mono_nonneg hm.aestronglyMeasurable (ae_of_all _ (smoothed_nonneg h0 t x)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  have hp := sub_pos.mpr hr.2
  refine (integral_mono (hi r hr) ((integrable_heatKernel_sub hp x).mul_const (B))
    (fun y ↦ mul_le_mul_of_nonneg_left ((le_abs_self (b r y)).trans (by simpa only [Real.norm_eq_abs] using hbnd r y))
      (heatKernel_nonneg _ _))).trans_eq ?_
  rw [integral_mul_const, integral_heatKernel_sub hp, one_mul]

/-- Nonnegative jointly measurable candidate, using an arbitrary measurable
extension off positive times. The equation concerns only positive times. -/
structure Mild (μ : FiniteMeasure ℝ) (A : Set ℝ) (n ξ γ c : ℝ) (w : ℝ → ℝ → ℝ) : Prop where
  support : MeasurableSet A
  radius : 0 ≤ n
  shift : 0 < ξ
  power : γ ∈ Icc 0 1
  drift : 0 ≤ c
  measurable : Measurable (Function.uncurry w)
  nonneg : ∀ t, 0 < t → ∀ x, 0 ≤ w t x
  equation : ∀ t, 0 < t → ∀ x, w t x = HeatStart.evolve μ t x -
    c * loss (fun r y ↦ cutoff A n ξ γ y (w r y)) t x

namespace Mild
variable {μ : FiniteMeasure ℝ} {w : ℝ → ℝ → ℝ} (h : Mild μ A n ξ γ c w)
include h

/-- Both Bochner integrals in the equation are genuine for each spatial point. -/
theorem convolution_integrable (t x : ℝ) :
    (∀ r ∈ Ioo 0 t, Integrable (fun y ↦ heatKernel (t-r) (x-y) *
      cutoff A n ξ γ y (w r y))) ∧
    IntegrableOn (smoothed (fun r y ↦ cutoff A n ξ γ y (w r y)) t x) (Ioo 0 t) := by
  let b := fun r y ↦ cutoff A n ξ γ y (w r y)
  have hb : Measurable (Function.uncurry b) := by
    apply (measurable_cutoff h.support n ξ γ).comp (f := fun p : ℝ × ℝ ↦ (p.2, w p.1 p.2))
    exact measurable_snd.prodMk h.measurable
  have h0 : ∀ r y, 0 ≤ b r y :=
    fun r y ↦ (cutoff_bounds A h.radius h.shift.le h.power.1 h.power.2 y (w r y)).1
  have hbnd (r y : ℝ) : ‖b r y‖ ≤ n ^ γ := by
    rw [Real.norm_of_nonneg (h0 _ _)]
    apply (cutoff_bounds A h.radius h.shift.le h.power.1 h.power.2 y (w r y)).2.trans
    by_cases hy : y ∈ Icc (-n) n
    · rw [indicator_of_mem hy]
    · rw [indicator_of_notMem hy]
      exact Real.rpow_nonneg h.radius _
  exact bounded_convolution_integrable hb h0 hbnd t x

theorem dominated (ht : 0 < t) (x : ℝ) : w t x ≤ HeatStart.evolve μ t x := by
  rw [h.equation _ ht x]
  exact sub_le_self _ (mul_nonneg h.drift (integral_nonneg (smoothed_nonneg
    (fun r y ↦ (cutoff_bounds A h.radius h.shift.le h.power.1 h.power.2 y (w r y)).1) t x)))

theorem integrable (ht : 0 < t) : Integrable (w t) := by
  have hm : Measurable (w t) := h.measurable.comp (measurable_const.prodMk measurable_id)
  exact (HeatStart.integrable μ ht).mono_nonneg hm.aestronglyMeasurable
    (ae_of_all _ (h.nonneg _ ht)) (ae_of_all _ (h.dominated ht))

theorem mass (ht : 0 < t) : (∫ x, w t x) ≤ μ.toMeasure.real univ :=
  (integral_mono (h.integrable ht) (HeatStart.integrable μ ht)
    (h.dominated ht)).trans_eq (HeatStart.mass μ ht)

theorem error (ht : 0 < t) :
    (∫ x, |w t x - HeatStart.evolve μ t x|) ≤ (2 * n * c * n ^ γ) * t := by
  let b := fun r y ↦ cutoff A n ξ γ y (w r y)
  have hb : Measurable (Function.uncurry b) := by
    apply (measurable_cutoff h.support n ξ γ).comp (f := fun p : ℝ × ℝ ↦ (p.2, w p.1 p.2))
    exact measurable_snd.prodMk h.measurable
  have h0 : ∀ r y, 0 ≤ b r y :=
    fun r y ↦ (cutoff_bounds A h.radius h.shift.le h.power.1 h.power.2 y (w r y)).1
  have hs (r : ℝ) : Integrable (b r) ∧ (∫ y, b r y) ≤ 2 * n * n ^ γ := by
    have hr : Measurable (w r) := h.measurable.comp (measurable_const.prodMk measurable_id)
    exact cutoff_mass h.support h.radius h.shift.le h.power.1 h.power.2 hr
  have he (x : ℝ) : |w t x - HeatStart.evolve μ t x| = c * loss b t x := by
    rw [abs_of_nonpos (sub_nonpos.mpr (h.dominated ht x)), h.equation _ ht x]
    dsimp [b]
    ring
  simp_rw [he, integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (loss_mass ht hb h0 hs).2 h.drift).trans_eq (by ring)

theorem weak_limit (f : ℝ →ᵇ ℝ) :
    Tendsto (fun t ↦ ∫ x, w t x * f x) (𝓝[>] 0) (𝓝 (∫ x, f x ∂μ.toMeasure)) := by
  apply HeatStart.weak_limit_of_linear_error μ f w (2 * n * c * n ^ γ)
  · filter_upwards [self_mem_nhdsWithin] with t ht using h.integrable ht
  · filter_upwards [self_mem_nhdsWithin] with t ht using h.error ht

end Mild
end Unified.Absorption
