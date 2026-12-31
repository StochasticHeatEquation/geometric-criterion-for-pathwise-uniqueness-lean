import Unified.Theory12.Energy

noncomputable section
open MeasureTheory Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12

open Real

def weight (η t : ℝ) := exp (-(η*t))
def dampCost (T η : ℝ) := ∫ t in Set.Ioo 0 T, weight η t * cap t

theorem weight_le {η t : ℝ} (hη : 0 ≤ η) (ht : 0 ≤ t) : weight η t ≤ 1 :=
  exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hη ht))

theorem weight_pos (η t : ℝ) : 0 < weight η t := exp_pos _

theorem dampCost_integrable {T η : ℝ} (hT : 0 < T) (hη : 0 ≤ η) :
    IntegrableOn (fun t => weight η t * cap t) (Set.Ioo 0 T) := by
  have hm : Measurable (fun t => weight η t * cap t) := by unfold weight cap; fun_prop
  refine (cap_integrable hT).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [Real.norm_of_nonneg (mul_nonneg (weight_pos _ _).le (cap_nonneg t))]
  exact mul_le_of_le_one_left (cap_nonneg _) (weight_le hη ht.1.le)

theorem dampCost_limit {T : ℝ} (hT : 0 < T) :
    Tendsto (dampCost T) atTop (𝓝 0) := by
  rw [← integral_zero ℝ ℝ (μ := volume.restrict (Set.Ioo 0 T))]
  unfold dampCost
  refine tendsto_integral_filter_of_dominated_convergence cap
    ((eventually_ge_atTop 0).mono fun _ hη => (dampCost_integrable hT hη).aestronglyMeasurable)
    ?_ (cap_integrable hT) ?_
  · filter_upwards [eventually_ge_atTop 0] with η hη
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (weight_pos _ _).le (cap_nonneg t))]
    exact mul_le_of_le_one_left (cap_nonneg _) (weight_le hη ht.1.le)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht' : 0 < t := ht.1
    have h : Tendsto (fun η => -(η*t)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const ht')
    simpa only [weight, Function.comp_apply, zero_mul] using (tendsto_exp_atBot.comp h).mul_const (cap t)

def weightedSquare (n : ℕ) (η y : ℝ) (p : ℝ × ℝ) :=
  weight η p.1 * density (box n) n p.1 p.2 y ^ 2

theorem weightedSquare_meas (n : ℕ) (η y : ℝ) : Measurable (weightedSquare n η y) :=
  (show Measurable (fun p : ℝ × ℝ => weight η p.1) by unfold weight; fun_prop).mul
    ((density_joint n measurable_fst measurable_snd measurable_const).pow_const 2)

theorem weightedSquare_nonneg (n : ℕ) (η y : ℝ) (p : ℝ × ℝ) :
    0 ≤ weightedSquare n η y p := mul_nonneg (weight_pos _ _).le (sq_nonneg _)

theorem weightedSpace {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 < t) (η y : ℝ) :
    Integrable (fun x => weightedSquare n η y (t,x)) ∧
    ‖∫ x, weightedSquare n η y (t,x)‖ ≤ weight η t * cap t := by
  have hi := density_integrable (box n) hn ht.le y
  have ha := (hi.mul_const (cap t)).const_mul (weight η t)
  have hb (x : ℝ) : ‖weightedSquare n η y (t,x)‖ ≤
      weight η t * (density (box n) n t x y * cap t) := by
    rw [Real.norm_of_nonneg (weightedSquare_nonneg _ _ _ _)]
    unfold weightedSquare
    simp only [sq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (density_cap _ hn ht _ _)
      (density_nonneg _ _ ht.le _ _)) (weight_pos _ _).le
  have hj : Integrable (fun x => weightedSquare n η y (t,x)) :=
    ha.mono' ((weightedSquare_meas _ _ _).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable (ae_of_all _ hb)
  refine ⟨hj,(norm_integral_le_integral_norm _).trans ((integral_mono hj.norm ha hb).trans ?_)⟩
  rw [integral_const_mul, integral_mul_const]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (cap_nonneg _)
    (density_mass_le _ hn ht.le _)) (weight_pos _ _).le

theorem weightedLag {n : ℕ} (hn : 0 < n) {T η : ℝ} (hT : 0 < T) (hη : 0 ≤ η) (y : ℝ) :
    Integrable ((slab T).indicator (weightedSquare n η y)) ∧
    (∫ p, (slab T).indicator (weightedSquare n η y) p) ≤ dampCost T η := by
  have hm := (weightedSquare_meas n η y).stronglyMeasurable
  have hi : Integrable (fun t => ∫ x, weightedSquare n η y (t,x))
      (volume.restrict (Set.Ioo 0 T)) := by
    refine (dampCost_integrable hT hη).mono' hm.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (weightedSpace hn ht.1 η y).2
  have hj : Integrable (weightedSquare n η y) ((volume.restrict (Set.Ioo 0 T)).prod volume) := by
    rw [integrable_prod_iff hm.aestronglyMeasurable]
    refine ⟨?_,?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact (weightedSpace hn ht.1 η y).1
    · simp only [Real.norm_of_nonneg (weightedSquare_nonneg _ _ _ _)]
      exact hi
  constructor
  · rw [integrable_indicator_iff (slab_measurable T)]
    rw [Measure.restrict_prod_eq_prod_univ] at hj
    exact hj
  · rw [integral_indicator (slab_measurable T)]
    change (∫ p, weightedSquare n η y p ∂((volume : Measure ℝ).prod volume).restrict
      (Set.Ioo 0 T ×ˢ Set.univ)) ≤ _
    rw [← Measure.restrict_prod_eq_prod_univ, integral_prod _ hj]
    apply integral_mono_ae hi (dampCost_integrable hT hη)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (le_abs_self _).trans (weightedSpace hn ht.1 η y).2

end Unified.Theory12
