import Unified.Theory12.Cells
import Mathlib.MeasureTheory.Function.Floor

noncomputable section
open MeasureTheory Filter Real Topology SheTheorem
open scoped BoundedContinuousFunction
namespace Unified.Theory12

def avg (n : ℕ) (g : ℝ →ᵇ ℝ) (j : ℤ) : ℝ := (∫ x in tile n j, g x) / (1/n)

def test (n : ℕ) (t : ℝ) (g : ℝ →ᵇ ℝ) (y : ℝ) : ℝ :=
  ∫ x, density (box n) n t x y * g x

theorem test_integrable {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    (g : ℝ →ᵇ ℝ) (y : ℝ) :
    Integrable (fun x => density (box n) n t x y * g x) :=
  (density_integrable _ hn ht.le y).mul_bdd g.continuous.aestronglyMeasurable
    (ae_of_all _ fun x => g.norm_coe_le_norm x)

theorem test_sum {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    (g : ℝ →ᵇ ℝ) (y : ℝ) :
    test n t g y = ∑' j, prob (box n) (t/(1/(n:ℝ))^2) (cell n y) j * avg n g j := by
  have h := integral_iUnion (s := tile n) (fun _ => measurableSet_Ico) (tile_disjoint hn)
    (test_integrable hn ht g y).integrableOn
  rw [tile_cover hn, setIntegral_univ] at h
  unfold test
  rw [h]
  refine tsum_congr fun j => ?_
  have eq : Set.EqOn (fun x => density (box n) n t x y * g x)
      (fun x => kernel (box n) (1/n) t (cell n y) j * g x) (tile n j) := by
    intro x hx
    simp only [density, (tile_iff hn _ _).mp hx]
  rw [setIntegral_congr_fun (show MeasurableSet (tile n j) from measurableSet_Ico) eq, integral_const_mul, kernel, avg]
  ring

theorem test_measurable (n : ℕ) (t : ℝ) (g : ℝ →ᵇ ℝ) : Measurable (test n t g) := by
  let h (i : ℤ) := ∫ x, kernel (box n) (1/n) t i (cell n x) * g x
  exact (measurable_of_countable h).comp (show Measurable (cell n) by unfold cell; apply Measurable.floor; fun_prop)

theorem test_bound {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    (g : ℝ →ᵇ ℝ) (y : ℝ) : ‖test n t g y‖ ≤ ‖g‖ := by
  have h := density_integrable (box n) hn ht.le y
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono (test_integrable hn ht g y).norm (h.mul_const ‖g‖) ?_).trans ?_
  · intro x
    simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (density_nonneg _ _ ht.le _ _)]
    exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm x) (density_nonneg _ _ ht.le _ _)
  · rw [integral_mul_const]
    exact mul_le_of_le_one_left (norm_nonneg _) (density_mass_le _ hn ht.le y)

theorem test_limit {t : ℝ} (ht : 0 < t) (g : ℝ →ᵇ ℝ) (y : ℝ) :
    Tendsto (fun n => test n t g y) atTop (𝓝 (∫ x, heatKernel t (x-y)*g x)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h := (killed_L1 ht y).mul_const ‖g‖
  rw [zero_mul] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hi := (heat_integrable ht y).mul_bdd g.continuous.aestronglyMeasurable
    (ae_of_all _ fun x => g.norm_coe_le_norm x)
  rw [dist_eq_norm, test, ← integral_sub (test_integrable hn ht g y) hi,
    ← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans ?_
  apply integral_mono ((test_integrable hn ht g y).sub hi).norm
    (((density_integrable _ hn ht.le y).sub (heat_integrable ht y)).abs.mul_const ‖g‖)
  intro x
  simp only [Pi.sub_apply]
  rw [← sub_mul, norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm x) (abs_nonneg _)

theorem initial_sum (ν : Measure ℝ) [IsFiniteMeasure ν] {n : ℕ} (hn : 0 < n)
    {t : ℝ} (ht : 0 < t) (g : ℝ →ᵇ ℝ) :
    (∫ y, test n t g y ∂ν) =
      ∑' i, ν.real (tile n i) * ∑' j, prob (box n) (t/(1/(n:ℝ))^2) i j * avg n g j := by
  have h : Integrable (test n t g) ν := (integrable_const ‖g‖).mono'
    (test_measurable n t g).aestronglyMeasurable (ae_of_all _ (test_bound hn ht g))
  have he := integral_iUnion (s := tile n) (fun _ => measurableSet_Ico)
    (tile_disjoint hn) h.integrableOn
  rw [tile_cover hn, setIntegral_univ] at he
  rw [he]
  refine tsum_congr fun i => ?_
  have e : Set.EqOn (test n t g)
      (fun _ => ∑' j, prob (box n) (t/(1/(n:ℝ))^2) i j * avg n g j) (tile n i) := by
    intro y hy
    rw [test_sum hn ht, (tile_iff hn _ _).mp hy]
  rw [setIntegral_congr_fun (show MeasurableSet (tile n i) from measurableSet_Ico) e, setIntegral_const, smul_eq_mul]

theorem finite_measure_limit (ν : Measure ℝ) [IsFiniteMeasure ν] {t : ℝ} (ht : 0 < t)
    (g : ℝ →ᵇ ℝ) :
    Tendsto (fun n : ℕ => ∑' i, ν.real (tile n i) *
      ∑' j, prob (box n) (t/(1/(n:ℝ))^2) i j * avg n g j) atTop
      (𝓝 (∫ y, ∫ x, heatKernel t (x-y) * g x ∂volume ∂ν)) := by
  have h : Tendsto (fun n => ∫ y, test n t g y ∂ν) atTop
      (𝓝 (∫ y, ∫ x, heatKernel t (x-y) * g x ∂volume ∂ν)) := by
    apply tendsto_integral_filter_of_norm_le_const
    · exact Eventually.of_forall fun n => (test_measurable n t g).aestronglyMeasurable
    · refine ⟨‖g‖, ?_⟩
      filter_upwards [eventually_gt_atTop 0] with n hn
      exact ae_of_all _ (test_bound hn ht g)
    · exact ae_of_all _ (test_limit ht g)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact initial_sum ν hn ht g

end Unified.Theory12
