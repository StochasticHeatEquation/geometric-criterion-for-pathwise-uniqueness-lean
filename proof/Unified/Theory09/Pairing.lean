import Unified.Theory09.Mollifier

open MeasureTheory Filter Topology
noncomputable section
namespace Unified.Theory09

theorem double_scale (K f : ℝ → ℝ) (c : ℝ) :
    (∫ t, c*f t * ∫ s, K (t-s) * (c*f s)) =
      c^2 * ∫ t, f t * ∫ s, K (t-s) * f s := by
  have h (t s : ℝ) : K (t-s) * (c*f s) = c*(K (t-s)*f s) := by ring
  simp_rw [h,integral_const_mul]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  ring

theorem unnormalize {z : ℝ} (hz : z ≠ 0) (a x : ℝ) (w u : ℝ → ℝ) :
    normalized a x 1 w u = fun t => z * normalized a x z w u t := by
  funext t
  unfold normalized
  rw [mul_one,mul_inv_rev,← mul_assoc z, mul_inv_cancel_left₀ hz]

/-- Restore the original unnormalized two-heat-weight pairing. The
z² factor cancels exactly before domination, so an upper bound on z is
unnecessary. Only a.e. positivity on the stopped time measure is used. -/
theorem unnormalized_cusp_limit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {φ : ℝ → ℝ} (hc : Continuous φ) (hk : HasCompactSupport φ)
    (hn : ∀ r, 0 ≤ φ r) (hi : (∫ r, φ r) = 1)
    {a W : ℝ} (x : ℝ) {w : ℝ → ℝ} {z : Ω → ℝ} {u : Ω → ℝ → ℝ}
    (ha : 0 < a) (hz : ∀ᵐ ω ∂μ, 0 < z ω)
    (hw : Measurable w) (hb : ∀ y, |w y| ≤ W)
    (hu : Measurable (Function.uncurry u)) (h2 : ∀ᵐ ω ∂μ, MemLp (u ω) 2 volume)
    (hclock : Integrable (fun ω => ∫ y, u ω y ^ 2) μ) (l : ℝ) :
    let n := fun ω => normalized a x (z ω) w (u ω)
    Tendsto (fun η => (-2*l) * ∫ ω, z ω ^ 2 * (∫ t, n ω t *
      (∫ s, dilate φ η (t-s)*n ω s)) ∂μ)
      (𝓝[>] (0:ℝ)) (𝓝 ((-2*l) * ∫ ω, z ω ^ 2 * (∫ t, n ω t ^ 2) ∂μ)) := by
  have H := stopped_cusp_diagonal hc hk hn hi x ha zero_lt_one
    (z := fun _ => 1) (.of_forall fun _ => le_rfl) hw hb measurable_const hu h2 hclock l
  have hlim : (∫ ω, ∫ t, normalized a x 1 w (u ω) t ^ 2 ∂volume ∂μ) =
      ∫ ω, z ω ^ 2 * (∫ t, normalized a x (z ω) w (u ω) t ^ 2) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hz] with ω hω
    rw [unnormalize hω.ne',← integral_const_mul]
    exact integral_congr_ae (.of_forall fun _ => mul_pow _ _ _)
  rw [hlim] at H
  refine H.congr' (.of_forall fun η => ?_)
  congr 1
  apply integral_congr_ae
  filter_upwards [hz] with ω hω
  rw [unnormalize hω.ne']
  exact double_scale _ _ _

end Unified.Theory09
