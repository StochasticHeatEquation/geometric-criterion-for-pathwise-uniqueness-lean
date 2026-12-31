import Unified.DotTakeover.G04Laplace.G04UIPayoffR2
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 900000
namespace G04.Dual.Grid

variable {S : Type*} [MeasurableSpace S] {M : Measure S}

/-- Integrate uniformly bounded mean payoffs against varying nonnegative
spatial profiles that converge in true whole-line L1. This is not a
pointwise spatial supremum or a uniform path moment. -/
theorem weighted_L1_mean_tendsto {G : ℕ → S → ℝ} {g : S → ℝ} {W : ℕ → S → ℝ} {w : S → ℝ}
    {K : ℝ} (hK : 0 ≤ K)
    (hG : ∀ n, Integrable (G n) M) (hg : Integrable g M)
    (hGn : ∀ n x, 0 ≤ G n x) (hgn : ∀ x, 0 ≤ g x)
    (hW : ∀ n, Measurable (W n)) (hw : Measurable w)
    (hWn : ∀ n, ∀ᵐ x ∂M, W n x ∈ Icc (0:ℝ) K)
    (hwn : ∀ᵐ x ∂M, w x ∈ Icc (0:ℝ) K)
    (hlim : ∀ᵐ x ∂M, Tendsto (fun n => W n x) atTop (𝓝 (w x)))
    (hL1 : Tendsto (fun n => ∫ x, |G n x-g x| ∂M) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, G n x*W n x ∂M) atTop (𝓝 (∫ x, g x*w x ∂M)) := by
  have hprod (n : ℕ) : Integrable (fun x => G n x*W n x) M := by
    apply ((hG n).const_mul K).mono' ((hG n).aestronglyMeasurable.mul (hW n).aestronglyMeasurable)
    filter_upwards [hWn n] with x hx
    change ‖G n x*W n x‖ ≤ K*G n x
    rw [Real.norm_of_nonneg (mul_nonneg (hGn n x) hx.1),mul_comm K]
    exact mul_le_mul_of_nonneg_left hx.2 (hGn n x)
  have hsame (n : ℕ) : Integrable (fun x => g x*W n x) M := by
    apply (hg.const_mul K).mono' (hg.aestronglyMeasurable.mul (hW n).aestronglyMeasurable)
    filter_upwards [hWn n] with x hx
    change ‖g x*W n x‖ ≤ K*g x
    rw [Real.norm_of_nonneg (mul_nonneg (hgn x) hx.1),mul_comm K]
    exact mul_le_mul_of_nonneg_left hx.2 (hgn x)
  have hdct : Tendsto (fun n => ∫ x, g x*W n x ∂M) atTop (𝓝 (∫ x, g x*w x ∂M)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => K*g x)
      (fun n => (hsame n).aestronglyMeasurable) (hg.const_mul K)
    · intro n
      filter_upwards [hWn n] with x hx
      rw [Real.norm_of_nonneg (mul_nonneg (hgn x) hx.1),mul_comm K]
      exact mul_le_mul_of_nonneg_left hx.2 (hgn x)
    · filter_upwards [hlim] with x hx
      exact hx.const_mul _
  have hdiff (n : ℕ) : |(∫ x, G n x*W n x ∂M) - (∫ x, g x*W n x ∂M)| ≤
      K * (∫ x, |G n x-g x| ∂M) := by
    rw [← integral_sub (hprod n) (hsame n)]
    calc
      _ ≤ ∫ x, |G n x*W n x-g x*W n x| ∂M := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (f:=fun x => G n x*W n x-g x*W n x) (μ:=M)
      _ ≤ ∫ x, K*|G n x-g x| ∂M := by
        apply integral_mono_ae ((hprod n).sub (hsame n)).abs (((hG n).sub hg).abs.const_mul K)
        filter_upwards [hWn n] with x hx
        change |G n x*W n x-g x*W n x| ≤ K*|G n x-g x|
        rw [← sub_mul,abs_mul,abs_of_nonneg hx.1,mul_comm K]
        exact mul_le_mul_of_nonneg_left hx.2 (abs_nonneg _)
      _ = _ := integral_const_mul _ _
  have hh := hL1.const_mul K
  have hh' : Tendsto (fun n => K * (∫ x, |G n x-g x| ∂M)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hh
  have hz : Tendsto (fun n => (∫ x, G n x*W n x ∂M) - (∫ x, g x*W n x ∂M)) atTop (𝓝 0) := by
    have hneg : Tendsto (fun n => -(K * (∫ x, |G n x-g x| ∂M))) atTop (𝓝 0) := by
      simpa only [neg_zero] using hh'.neg
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hneg hh'
      (fun n => (abs_le.mp (hdiff n)).1) (fun n => (abs_le.mp (hdiff n)).2)
  have h := hz.add hdct
  simpa only [sub_add_cancel,zero_add] using h

end G04.Dual.Grid
#print axioms G04.Dual.Grid.weighted_L1_mean_tendsto
