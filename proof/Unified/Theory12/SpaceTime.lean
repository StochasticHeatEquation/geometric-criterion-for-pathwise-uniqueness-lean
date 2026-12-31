import Unified.Theory12.Pair
import Unified.Theory12.Matrix
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open MeasureTheory Filter Real Topology SheTheorem
namespace Unified.Theory12

def cap (t : ℝ) := √(π/(2*t/π^2))/(2*π)

theorem cap_nonneg (t : ℝ) : 0 ≤ cap t := by unfold cap; positivity

theorem cap_integrable {T : ℝ} (hT : 0 < T) : IntegrableOn cap (Set.Ioo 0 T) := by
  have hi := (intervalIntegral.integrableOn_Ioo_rpow_iff hT).mpr
    (by norm_num : (-1:ℝ) < -(1/2:ℝ))
  refine IntegrableOn.congr_fun (hi.const_mul (cap 1)) ?_ measurableSet_Ioo
  intro t ht
  have h : 0 < t := ht.1
  change cap 1 * t ^ (-(1/2:ℝ)) = cap t
  unfold cap
  rw [Real.rpow_neg h.le, ← Real.sqrt_eq_rpow,
    show π/(2*t/π^2) = π/(2*1/π^2)/t by field_simp,
    Real.sqrt_div (x := π/(2*1/π^2)) (by positivity)]
  ring

theorem density_cap (D : Set ℤ) {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    density D n t x y ≤ cap t :=
  uniform_estimate ht (by positivity) D (cell n y) (cell n x)

theorem heat_cap {t : ℝ} (ht : 0 < t) (x y : ℝ) : heatKernel t (x-y) ≤ cap t := by
  have h : Tendsto (fun n => density Set.univ n t x y) atTop (𝓝 (heatKernel t (x-y))) := by
    simpa only [heatKernel, ite_eq_left ht] using free_pointwise ht x y
  exact le_of_tendsto h ((eventually_gt_atTop 0).mono fun n hn => density_cap _ hn ht _ _)

def err (n : ℕ) (y : ℝ) (p : ℝ × ℝ) :=
  density (box n) n p.1 p.2 y - heatKernel p.1 (p.2-y)

theorem err_measurable (n : ℕ) (y : ℝ) : Measurable (err n y) := by
  have hc : Measurable (fun p : ℝ × ℝ => cell n p.2) :=
    (measurable_const.mul measurable_snd).floor
  have hd : Measurable (fun p : ℝ × ℝ => density (box n) n p.1 p.2 y) := by
    let F (k : ℕ) (p : ℝ × ℝ) :=
      clock (p.1 / (1/(n:ℝ))^2) k * walk (box n) k (cell n y) (cell n p.2)
    have hf (k : ℕ) : Measurable (F k) := by
      have h₁ : Measurable (fun p : ℝ × ℝ => clock (p.1/(1/(n:ℝ))^2) k) := by
        unfold clock
        fun_prop
      exact h₁.mul ((measurable_of_countable (walk (box n) k (cell n y))).comp hc)
    exact (Measurable.tsum hf).div_const (1/(n:ℝ))
  have hg : Measurable (fun p : ℝ × ℝ => heatKernel p.1 (p.2-y)) := by
    unfold heatKernel
    refine Measurable.ite (measurableSet_lt measurable_const measurable_fst) ?_ measurable_const
    fun_prop
  exact hd.sub hg

theorem err_bound {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    |err n y (t,x)| ≤ cap t := by
  change |density (box n) n t x y - heatKernel t (x-y)| ≤ cap t
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (heatKernel_nonneg _ _)).trans (density_cap _ hn ht x y),
    (sub_le_self _ (density_nonneg _ n ht.le _ _)).trans (heat_cap ht x y)⟩

theorem err_integrable (n : ℕ) (hn : 0 < n) {t : ℝ} (ht : 0 < t) (y : ℝ) :
    Integrable (fun x => err n y (t,x)) :=
  (density_integrable (box n) hn ht.le y).sub (heat_integrable ht y)

def squareErr (n : ℕ) (y : ℝ) (p : ℝ × ℝ) := err n y p ^ 2

theorem square_measurable (n : ℕ) (y : ℝ) : Measurable (squareErr n y) :=
  (err_measurable n y).pow_const 2

theorem square_space {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 < t) (y : ℝ) :
    Integrable (fun x => squareErr n y (t,x)) := by
  simp only [squareErr, sq]
  exact (err_integrable n hn ht y).mul_bdd (err_integrable n hn ht y).aestronglyMeasurable
    (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using err_bound hn ht x y)

theorem square_bound {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 < t) (y : ℝ) :
    (∫ x, squareErr n y (t,x)) ≤ (∫ x, |err n y (t,x)|) * cap t := by
  rw [← integral_mul_const]
  apply integral_mono (square_space hn ht y) ((err_integrable n hn ht y).abs.mul_const _)
  intro x
  change err n y (t,x) ^ 2 ≤ |err n y (t,x)| * cap t
  rw [← sq_abs, sq]
  exact mul_le_mul_of_nonneg_left (err_bound hn ht x y) (abs_nonneg _)

theorem square_dom {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 < t) (y : ℝ) :
    ‖∫ x, squareErr n y (t,x)‖ ≤ 2 * cap t := by
  have hz : 0 ≤ ∫ x, squareErr n y (t,x) := integral_nonneg fun _ => sq_nonneg _
  rw [Real.norm_of_nonneg hz]
  refine (square_bound hn ht y).trans (mul_le_mul_of_nonneg_right ?_ (cap_nonneg t))
  have hd := density_integrable (box n) hn ht.le y
  have hg := heat_integrable ht y
  refine (integral_mono (err_integrable n hn ht y).abs (hd.add hg) ?_).trans ?_
  · intro x
    change |density (box n) n t x y - heatKernel t (x-y)| ≤
      density (box n) n t x y + heatKernel t (x-y)
    exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (density_nonneg _ _ ht.le _ _),
      abs_of_nonneg (heatKernel_nonneg _ _)])
  · simp only [Pi.add_apply, integral_add hd hg, heat_mass ht y]
    linarith [density_mass_le (box n) hn ht.le y]

theorem square_limit {t : ℝ} (ht : 0 < t) (y : ℝ) :
    Tendsto (fun n => ∫ x, squareErr n y (t,x)) atTop (𝓝 0) := by
  have h := (killed_L1 ht y).mul_const (cap t)
  rw [zero_mul] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact square_bound hn ht y

theorem square_product {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 0 < n) (y : ℝ) :
    Integrable (squareErr n y) ((volume.restrict (Set.Ioo 0 T)).prod volume) := by
  rw [integrable_prod_iff (square_measurable n y).aestronglyMeasurable]
  constructor
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0:ℝ)) (b := T))]
      with t ht
    exact square_space hn ht.1 y
  · have he (p : ℝ × ℝ) : ‖squareErr n y p‖ = squareErr n y p :=
      Real.norm_of_nonneg (sq_nonneg _)
    simp_rw [he]
    refine ((cap_integrable hT).const_mul 2).mono'
      (square_measurable n y).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact square_dom hn ht.1 y

theorem space_time_L2 {T : ℝ} (hT : 0 < T) (y : ℝ) :
    Tendsto (fun n => ∫ p, squareErr n y p ∂(volume.restrict (Set.Ioo 0 T)).prod volume)
      atTop (𝓝 0) := by
  have h : Tendsto (fun n => ∫ t in Set.Ioo 0 T, ∫ x, squareErr n y (t,x)) atTop
      (𝓝 (∫ _ : ℝ in Set.Ioo 0 T, (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => 2 * cap t)
      (Eventually.of_forall fun n =>
        (square_measurable n y).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable)
      ?_ ((cap_integrable hT).const_mul 2) ?_
    · filter_upwards [eventually_gt_atTop 0] with n hn
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact square_dom hn ht.1 y
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact square_limit ht.1 y
  rw [integral_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (integral_prod _ (square_product hT hn y)).symm

theorem space_time_any (T y : ℝ) :
    Tendsto (fun n => ∫ p, squareErr n y p ∂(volume.restrict (Set.Ioo 0 T)).prod volume)
      atTop (𝓝 0) := by
  rcases lt_or_ge 0 T with h | h
  · exact space_time_L2 h y
  · simp [Set.Ioo_eq_empty_of_le h]

end Unified.Theory12
