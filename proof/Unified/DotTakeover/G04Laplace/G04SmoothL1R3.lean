import Unified.DotTakeover.G04Laplace.G04SmoothContR2
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
open MeasureTheory Set Filter Unified SheTheorem
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
set_option maxHeartbeats 800000
namespace G04.Dual.Smooth

theorem evolve_tendsto {I : Type*} {l : Filter I} {a : I → ℝ} {r : ℝ} (hr : 0 < r)
    {μs : I → FiniteMeasure ℝ} {μ : FiniteMeasure ℝ}
    (ha : Tendsto a l (𝓝 r)) (hμ : Tendsto μs l (𝓝 μ)) (x : ℝ) :
    Tendsto (fun n => HeatStart.evolve (μs n) (a n) x) l (𝓝 (HeatStart.evolve μ r x)) := by
  have he (h : ℝ) (ν : FiniteMeasure ℝ) : pair h (dirac x) ν = HeatStart.evolve ν h x := by
    simp [pair,dirac]
  simpa only [he] using pair_tendsto hr ha (tendsto_const_nhds (x:=dirac x)) hμ

/-- Scheffé convergence of real nonnegative integrable profiles, proved
using the dominated convergence of their common part. -/
theorem scheffe {E : Type*} [MeasurableSpace E] {M : Measure E}
    {f : ℕ → E → ℝ} {g : E → ℝ}
    (hf : ∀ n, Integrable (f n) M) (hg : Integrable g M)
    (hnf : ∀ n x, 0 ≤ f n x) (hng : ∀ x, 0 ≤ g x)
    (hp : ∀ᵐ x ∂M, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (hi : Tendsto (fun n => ∫ x, f n x ∂M) atTop (𝓝 (∫ x, g x ∂M))) :
    Tendsto (fun n => ∫ x, |f n x - g x| ∂M) atTop (𝓝 0) := by
  let u (n : ℕ) (x : E) := min (f n x) (g x)
  have hu (n : ℕ) : Integrable (u n) M := by
    have hm : AEMeasurable (u n) M :=
      continuous_min.measurable.comp_aemeasurable ((hf n).aemeasurable.prodMk hg.aemeasurable)
    apply hg.mono' hm.aestronglyMeasurable
    filter_upwards with x
    rw [show u n x = min (f n x) (g x) by rfl,Real.norm_of_nonneg (le_min (hnf n x) (hng x))]
    exact min_le_right _ _
  have hlim : Tendsto (fun n => ∫ x, u n x ∂M) atTop (𝓝 (∫ x, g x ∂M)) :=
    tendsto_integral_of_dominated_convergence g (fun n => (hu n).aestronglyMeasurable) hg
      (fun n => ae_of_all _ fun x => by
        change ‖min (f n x) (g x)‖ ≤ g x
        rw [Real.norm_of_nonneg (le_min (hnf n x) (hng x))]
        exact min_le_right _ _)
      (hp.mono fun x hx => by
        simpa [u] using hx.min (tendsto_const_nhds (x:=g x)))
  have he (n : ℕ) : (∫ x, |f n x-g x| ∂M) =
      (∫ x, f n x ∂M) + (∫ x, g x ∂M) - 2*(∫ x, u n x ∂M) := by
    have eq : (fun x => |f n x-g x|) = fun x => f n x + g x - 2*u n x := by
      funext x
      rcases le_total (f n x) (g x) with h|h
      · rw [abs_of_nonpos (sub_nonpos.mpr h),show u n x = f n x from min_eq_left h]; ring
      · rw [abs_of_nonneg (sub_nonneg.mpr h),show u n x = g x from min_eq_right h]; ring
    rw [eq]
    change (∫ x, (f n + g) x - (fun x => 2*u n x) x ∂M) = _
    rw [integral_sub ((hf n).add hg) ((hu n).const_mul 2)]
    simp only [Pi.add_apply]
    rw [integral_add (hf n) hg,integral_const_mul]
  simp_rw [he]
  have hh := (hi.add (tendsto_const_nhds (x:=∫ x, g x ∂M))).sub (tendsto_const_nhds (x:=(2:ℝ)).mul hlim)
  rw [show (∫ x, g x ∂M) + (∫ x, g x ∂M) - 2*(∫ x, g x ∂M) = 0 by ring] at hh
  exact hh

/-- Weakly convergent finite initial states smoothed at a convergent strictly
positive lag converge in L¹ over the entire real line, not just compact sets. -/
theorem evolve_L1_tendsto {a : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    {μs : ℕ → FiniteMeasure ℝ} {μ : FiniteMeasure ℝ}
    (ha : Tendsto a atTop (𝓝 r)) (hap : ∀ n, 0 < a n) (hμ : Tendsto μs atTop (𝓝 μ)) :
    Tendsto (fun n => ∫ x, |HeatStart.evolve (μs n) (a n) x - HeatStart.evolve μ r x|)
      atTop (𝓝 0) := by
  apply scheffe (fun n => HeatStart.integrable _ (hap n)) (HeatStart.integrable _ hr)
    (fun n => HeatStart.nonneg _ _) (HeatStart.nonneg _ _)
    (ae_of_all _ (evolve_tendsto hr ha hμ))
  simp_rw [HeatStart.mass _ (hap _),HeatStart.mass _ hr,measureReal_def,← FiniteMeasure.ennreal_mass,ENNReal.coe_toReal]
  exact NNReal.continuous_coe.continuousAt.tendsto.comp hμ.mass

theorem rpow_lipschitz_bounded {α K x y : ℝ} (ha : 1 ≤ α) (hx : x ∈ Icc 0 K) (hy : y ∈ Icc 0 K) :
    |x^α-y^α| ≤ (α*K^(α-1))*|x-y| := by
  have hb (z : ℝ) (hz : z ∈ Icc 0 K) : ‖α*z^(α-1)‖ ≤ α*K^(α-1) := by
    rw [Real.norm_of_nonneg (mul_nonneg (zero_le_one.trans ha) (Real.rpow_nonneg hz.1 _))]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hz.1 hz.2 (sub_nonneg.mpr ha)) (zero_le_one.trans ha)
  exact (convex_Icc (0:ℝ) K).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=fun z : ℝ => z^α) (f':=fun z => α*z^(α-1))
    (fun z _ => (Real.hasDerivAt_rpow_const (p:=α) (Or.inr ha)).hasDerivWithinAt)
    hb hy hx

theorem power_L1_tendsto {E : Type*} [MeasurableSpace E] {M : Measure E}
    {f : ℕ → E → ℝ} {g : E → ℝ}
    {α K : ℝ} (ha : 1 ≤ α) (hK : 0 ≤ K)
    (hf : ∀ n, Integrable (f n) M) (hg : Integrable g M)
    (hnf : ∀ n x, f n x ∈ Icc 0 K) (hng : ∀ x, g x ∈ Icc 0 K)
    (hp : Tendsto (fun n => ∫ x, |f n x-g x| ∂M) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, |(f n x)^α-(g x)^α| ∂M) atTop (𝓝 0) := by
  have hK' : 0 ≤ α*K^(α-1) := mul_nonneg (zero_le_one.trans ha) (Real.rpow_nonneg hK _)
  have hbd (n : ℕ) : Integrable (fun x => (α*K^(α-1))*|f n x-g x|) M :=
    (((hf n).sub hg).abs).const_mul _
  have hi (n : ℕ) : Integrable (fun x => |(f n x)^α-(g x)^α|) M := by
    apply (hbd n).mono'
    · have hf' : AEMeasurable (fun x => (f n x)^α) M :=
        (Real.continuous_rpow_const (zero_le_one.trans ha)).measurable.comp_aemeasurable (hf n).aemeasurable
      have hg' : AEMeasurable (fun x => (g x)^α) M :=
        (Real.continuous_rpow_const (zero_le_one.trans ha)).measurable.comp_aemeasurable hg.aemeasurable
      exact (continuous_abs.measurable.comp_aemeasurable (hf'.sub hg')).aestronglyMeasurable
    · filter_upwards with x
      rw [Real.norm_eq_abs,abs_abs]
      exact rpow_lipschitz_bounded ha (hnf n x) (hng x)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun n => (α*K^(α-1))*(∫ x,|f n x-g x| ∂M)) atTop (𝓝 0) by simpa using hp.const_mul (α*K^(α-1)))
  · intro n
    exact integral_nonneg fun x => abs_nonneg _
  · intro n
    change (∫ x, |(f n x)^α-(g x)^α| ∂M) ≤ (α*K^(α-1))*(∫ x, |f n x-g x| ∂M)
    rw [← integral_const_mul]
    exact integral_mono (hi n) (hbd n) (fun x => rpow_lipschitz_bounded ha (hnf n x) (hng x))

end G04.Dual.Smooth
#print axioms G04.Dual.Smooth.evolve_tendsto
#print axioms G04.Dual.Smooth.scheffe
#print axioms G04.Dual.Smooth.evolve_L1_tendsto
#print axioms G04.Dual.Smooth.rpow_lipschitz_bounded
#print axioms G04.Dual.Smooth.power_L1_tendsto
