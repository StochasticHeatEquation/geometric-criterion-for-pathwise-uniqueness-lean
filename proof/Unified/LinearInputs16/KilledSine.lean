import Unified.LinearInputs16.KilledBoundary
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace BigOperators
namespace Unified.LinearInputs16
open Unified.Theory10

theorem exitSum_integrable (V : Window) (T : ℝ≥0) (n : ℕ) (x k : ℝ) :
    Integrable (exitSum V T n x k) canonicalWiener := by
  exact integrable_finsetSum _ (fun j _ => exitTerm_integrable V T n j x k)

theorem exit_integral_tendsto {a b x k : ℝ} (T : ℝ≥0)
    (ha : Real.sin (k*a) = 0) (hb : Real.sin (k*b) = 0) :
    Tendsto (fun n : ℕ => ∫ w, exitSum (interval a b) T n x k w ∂canonicalWiener) atTop (𝓝 0) := by
  have he := tendsto_integral_of_dominated_convergence (μ:=canonicalWiener)
    (F:=fun n => exitSum (interval a b) T n x k) (f:=fun _ => (0:ℝ))
    (fun _ => Real.exp ((T:ℝ)*k^2/2))
    (fun n => (exitSum_integrable (interval a b) T n x k).aestronglyMeasurable)
    (integrable_const _)
    (fun n => ae_of_all _ (exitSum_bound (interval a b) T n x k))
    (ae_of_all _ (exitSum_tendsto T ha hb))
  simpa only [integral_zero] using he

theorem sineWeight_killed_constant {a b x k : ℝ} (T : ℝ≥0)
    (ha : Real.sin (k*a) = 0) (hb : Real.sin (k*b) = 0) :
    (∫ w : Traj in (interval a b).live ((T:ℝ),x), sineWeight k x T w ∂canonicalWiener) =
      ∫ w : Traj in (interval a b).live (0,x), sineWeight k x 0 w ∂canonicalWiener := by
  let C := (∫ w : Traj in (interval a b).live (0,x), sineWeight k x 0 w ∂canonicalWiener) -
      (∫ w : Traj in (interval a b).live ((T:ℝ),x), sineWeight k x T w ∂canonicalWiener)
  have hc : ∀ᶠ n : ℕ in atTop, (∫ w, exitSum (interval a b) T n x k w ∂canonicalWiener) = C := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have he := live_integral_grid (interval a b) T (by omega : n ≠ 0) x k
    unfold C
    linarith
  have hz := tendsto_nhds_unique ((exit_integral_tendsto T ha hb).congr' hc) tendsto_const_nhds
  unfold C at hz
  linarith

theorem initial_sine {a b x : ℝ} (k : ℝ) (hx : x ∈ Ioo a b) :
    (∫ w : Traj in (interval a b).live (0,x), sineWeight k x 0 w ∂canonicalWiener) =
      Real.sin (k*x) := by
  rw [← integral_indicator ((interval a b).live_meas (0,x))]
  have h0 := canonicalWiener_brownian.toIsPreBrownianReal.eval_zero_ae_eq_zero
  have he : ((interval a b).live (0,x)).indicator (sineWeight k x 0) =ᵐ[canonicalWiener]
      (fun _ => Real.sin (k*x)) := by
    filter_upwards [h0] with w hw
    have hL : w ∈ (interval a b).live (0,x) := by
      rw [Window.live_iff]
      intro r hr
      have hr0 : r = 0 := by simpa using hr
      subst r
      simpa [interval,hw] using hx
    rw [indicator_of_mem hL]
    simp [sineWeight,hw]
  rw [integral_congr_ae he,integral_const]
  simp

theorem killed_sine {a b x k : ℝ} (T : ℝ≥0) (hx : x ∈ Ioo a b)
    (ha : Real.sin (k*a) = 0) (hb : Real.sin (k*b) = 0) :
    (∫ y, Real.sin (k*y) ∂(interval a b).trans canonicalWiener ((T:ℝ),x)) =
      Real.exp (-(T:ℝ)*k^2/2) * Real.sin (k*x) := by
  have hw := sineWeight_killed_constant (a:=a) (b:=b) (x:=x) (k:=k) T ha hb
  rw [initial_sine k hx] at hw
  simp only [sineWeight,integral_const_mul] at hw
  change (∫ y, Real.sin (k*y) ∂(canonicalWiener.restrict ((interval a b).live ((T:ℝ),x))).map
    (endpoint ((T:ℝ),x))) = _
  have hm : Measurable (fun y : ℝ => Real.sin (k*y)) := Real.continuous_sin.measurable.comp (measurable_const.mul measurable_id)
  rw [integral_map (Window.eval_meas ((T:ℝ),x)).aemeasurable hm.aestronglyMeasurable]
  simp only [endpoint,Real.toNNReal_coe]
  have hmul := congrArg (fun z => Real.exp (-(T:ℝ)*k^2/2) * z) hw
  rw [← mul_assoc,← Real.exp_add] at hmul
  have hz : -(T:ℝ)*k^2/2 + (T:ℝ)*k^2/2 = 0 := by ring
  rw [hz,Real.exp_zero,one_mul] at hmul
  exact hmul

end Unified.LinearInputs16
#print axioms Unified.LinearInputs16.killed_sine
