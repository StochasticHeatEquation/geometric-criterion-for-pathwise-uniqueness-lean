import Unified.L15Boundary.ScalarSplit
import Unified.ResolveIdentify
import Mathlib.Geometry.Manifold.SmoothApprox
open MeasureTheory ProbabilityTheory Set Filter Topology Unified
open Unified.Local17.Physical
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEUnified.BoundaryFive
namespace CriticalWhite
set_option maxHeartbeats 2000000
local notation "FM" => FiniteMeasure ℝ

def measureLaplace (m : Measure FM) (f : ℝ →ᵇ ℝ) : ℝ :=
  ∫ ν, Real.exp (-Gaussian.pair ν f) ∂m

theorem measureLaplace_sum (m n : Measure FM) [IsFiniteMeasure m] [IsFiniteMeasure n]
    (f : ℝ →ᵇ ℝ) (hf : ∀ x, 0 ≤ f x) :
    measureLaplace ((m.prod n).map sumStates) f = measureLaplace m f * measureLaplace n f := by
  unfold measureLaplace
  rw [integral_map sumStates_meas.aemeasurable (Resolve.measurable_laplace f hf).aestronglyMeasurable]
  have e (a b : FM) : Gaussian.pair (a+b) f = Gaussian.pair a f + Gaussian.pair b f :=
    integral_add_measure (f.integrable _) (f.integrable _)
  simp_rw [sumStates,e,neg_add,Real.exp_add]
  exact integral_prod_mul (fun ν => Real.exp (-Gaussian.pair ν f))
    (fun ν => Real.exp (-Gaussian.pair ν f))

/-- Smooth the square root and square. This retains nonnegativity and
compact support of each test while approximating all nonnegative compact
continuous probes used by the existing random-measure determining theorem. -/
theorem smooth_nonnegative_approx (f : ℝ →ᵇ ℝ) (hf : ∀ x, 0 ≤ f x)
    (hc : HasCompactSupport f) :
    ∃ g : ℕ → (ℝ →ᵇ ℝ), (∀ n, ContDiff ℝ (↑(⊤ : ℕ∞)) (g n) ∧ HasCompactSupport (g n)) ∧
      (∀ n x, 0 ≤ g n x) ∧ ∃ M : ℝ, (∀ n x, ‖g n x‖ ≤ M) ∧
      ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (f x)) := by
  let r : ℝ → ℝ := fun x => Real.sqrt (f x)
  have hr : Continuous r := f.continuous.sqrt
  have hr' : HasCompactSupport r := hc.mono (by
    intro x hx
    change r x ≠ 0 at hx
    change f x ≠ 0
    intro e
    exact hx (by simp [r,e]))
  have A (n : ℕ) : ∃ p : ℝ → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) p ∧
      (∀ x, dist (p x) (r x) < 1/((n:ℝ)+1)) ∧ Function.support p ⊆ Function.support r := by
    exact hr.exists_contDiff_approx ⊤ (ε:=fun _ => 1/((n:ℝ)+1)) continuous_const
      (fun _ => by positivity)
  choose p hp hd hsub using A
  let M := Real.sqrt ‖f‖ + 1
  have b (n : ℕ) (x : ℝ) : |p n x| ≤ M := by
    have hx : f x ≤ ‖f‖ := by simpa only [Real.norm_of_nonneg (hf x)] using f.norm_coe_le_norm x
    have h0 : 0 ≤ r x := Real.sqrt_nonneg _
    have hx' : r x ≤ Real.sqrt ‖f‖ := Real.sqrt_le_sqrt hx
    have h1 := hd n x
    rw [Real.dist_eq] at h1
    have h2 := abs_add_le (p n x-r x) (r x)
    rw [sub_add_cancel,abs_of_nonneg h0] at h2
    have hb : 1/((n:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) n])
    unfold M
    linarith
  let g (n : ℕ) : ℝ →ᵇ ℝ := .ofNormedAddCommGroup (fun x => p n x ^ 2)
    ((hp n).pow 2).continuous (M^2) (fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs (p n x)]
      exact pow_le_pow_left₀ (abs_nonneg _) (b n x) 2)
  have hc' (n : ℕ) : HasCompactSupport (fun x => p n x ^ 2) := by
    apply (hr'.mono (hsub n)).mono
    intro x hx
    change p n x ^ 2 ≠ 0 at hx
    change p n x ≠ 0
    intro e
    exact hx (by simp [e])
  refine ⟨g,fun n => ⟨(hp n).pow 2, hc' n⟩,
    fun n x => sq_nonneg _,M^2,?_,?_⟩
  · intro n x
    change ‖p n x ^ 2‖ ≤ M^2
    rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs (p n x)]
    exact pow_le_pow_left₀ (abs_nonneg _) (b n x) 2
  intro x
  have h : Tendsto (fun n => p n x) atTop (𝓝 (r x)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)] with n hn
    exact (hd n x).trans hn
  have h' := h.pow 2
  change Tendsto (fun n => p n x ^ 2) atTop (𝓝 (f x))
  simpa only [r,Real.sq_sqrt (hf x)] using h'

theorem laplace_limit (m : Measure FM) [IsFiniteMeasure m]
    {f : ℝ →ᵇ ℝ} {g : ℕ → (ℝ →ᵇ ℝ)}
    (_hf : ∀ x, 0 ≤ f x) (hg : ∀ n x, 0 ≤ g n x) {M : ℝ}
    (hM : ∀ n x, ‖g n x‖ ≤ M)
    (h : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => measureLaplace m (g n)) atTop (𝓝 (measureLaplace m f)) := by
  have hp (ν : FM) : Tendsto (fun n => Gaussian.pair ν (g n)) atTop
      (𝓝 (Gaussian.pair ν f)) := by
    unfold Gaussian.pair
    exact tendsto_integral_filter_of_dominated_convergence (fun _ => M)
      (Eventually.of_forall fun n => (g n).continuous.aestronglyMeasurable)
      (Eventually.of_forall fun n => ae_of_all _ (hM n))
      (integrable_const _) (ae_of_all _ h)
  unfold measureLaplace
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
    (Eventually.of_forall fun n => (Resolve.measurable_laplace (g n) (hg n)).aestronglyMeasurable)
    (Eventually.of_forall fun n => ae_of_all _ fun ν => ?_)
    (integrable_const _) (ae_of_all _ fun ν => (Real.continuous_exp.continuousAt.tendsto.comp (hp ν).neg))
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (integral_nonneg (hg n)))

theorem laplace_ext_smooth {p q : Measure FM} [IsFiniteMeasure p] [IsFiniteMeasure q]
    (H : ∀ (f : ℝ →ᵇ ℝ), (∀ x, 0 ≤ f x) → ContDiff ℝ (↑(⊤ : ℕ∞)) f →
      HasCompactSupport f → measureLaplace p f = measureLaplace q f) : p = q := by
  apply Resolve.laplace_ext_countable
  intro l
  let f := Resolve.determiningTest l
  have hf := Resolve.determiningTest_nonneg l
  obtain ⟨g,hs,hg,M,hM,hlim⟩ := smooth_nonnegative_approx f hf (Resolve.determiningTest_compact l)
  have a := laplace_limit p hf hg hM hlim
  have b := laplace_limit q hf hg hM hlim
  exact tendsto_nhds_unique a (b.congr' (Eventually.of_forall fun n => (H (g n) (hg n) (hs n).1 (hs n).2).symm))

theorem scalar_of_smooth {K : Unified.Local17.Physical.Law} {t : ℝ≥0}
    [∀ s, IsMarkovKernel (K s)]
    (H : ∀ ν δ : FM, ν ≠ 0 → δ ≠ 0 → ∀ f : ℝ →ᵇ ℝ,
      (∀ x, 0 ≤ f x) → ContDiff ℝ (↑(⊤ : ℕ∞)) f → HasCompactSupport f →
      measureLaplace (K t (ν+δ)) f = measureLaplace (K t ν) f * measureLaplace (K t δ) f) :
    ScalarSplit K t := by
  have c : ConvolutionAt K t := by
    intro ν δ hn hd
    apply laplace_ext_smooth
    intro f hf hs hc
    rw [measureLaplace_sum _ _ f hf,H ν δ hn hd f hf hs hc]
  intro ν δ hn hd I L
  rw [← c ν δ hn hd,characteristic_sum]

#print axioms measureLaplace_sum
#print axioms smooth_nonnegative_approx
#print axioms laplace_limit
#print axioms laplace_ext_smooth
#print axioms scalar_of_smooth
end CriticalWhite
end SHEUnified.BoundaryFive
