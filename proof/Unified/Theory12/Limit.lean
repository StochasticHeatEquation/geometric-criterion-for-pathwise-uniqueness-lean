import Unified.Theory12.Fourier

noncomputable section
open MeasureTheory Filter Real Topology
namespace Unified.Theory12

theorem mesh_zero : Tendsto (fun n : ℕ => (1:ℝ)/n) atTop (𝓝 0) :=
  tendsto_one_div_atTop_nhds_zero_nat

theorem cell_limit (x : ℝ) :
    Tendsto (fun n : ℕ => (1/(n:ℝ))*cell n x) atTop (𝓝 x) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto (fun n : ℕ => x-1/(n:ℝ)) atTop (𝓝 x) by
      simpa using (tendsto_const_nhds (x := x)).sub mesh_zero)
    tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    dsimp [cell]
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    rw [sub_mul, inv_mul_cancel₀ (by positivity)]
    linarith [Int.lt_floor_add_one ((n:ℝ)*x)]
  · filter_upwards [eventually_gt_atTop 0] with n hn
    dsimp [cell]
    rw [one_div, inv_mul_eq_div, div_le_iff₀ (by positivity), mul_comm x]
    exact Int.floor_le _

theorem symbol_limit (r : ℝ) :
    Tendsto (fun n : ℕ => symbol (1/n) r) atTop (𝓝 (r^2/2)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h : Tendsto (fun n : ℕ => (1/(n:ℝ))^2 * r^4 / 24) atTop (𝓝 0) := by
    simpa using ((mesh_zero.pow 2).mul_const (r^4)).div_const 24
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Real.dist_eq]
  exact symbol_error (by positivity) r

theorem integrand_limit (t x y r : ℝ) :
    Tendsto (fun n : ℕ => integrand (1/n) t (1/n*cell n y-1/n*cell n x) r)
      atTop (𝓝 (cos (r*(y-x)) * exp (-t*(r^2/2)))) := by
  have h := (mesh_zero.mul_const r)
  have h₁ : ∀ᶠ n : ℕ in atTop, 1/(n:ℝ)*r ∈ Set.Ioo (-π) π :=
    h.eventually (Ioo_mem_nhds (by simpa using neg_lt_zero.mpr pi_pos) (by simpa using pi_pos))
  have hc := Real.continuous_cos.continuousAt.tendsto.comp
    (((cell_limit y).sub (cell_limit x)).const_mul r)
  have he := Real.continuous_exp.continuousAt.tendsto.comp ((symbol_limit r).const_mul (-t))
  refine (hc.mul he).congr' ?_
  filter_upwards [h₁, eventually_gt_atTop 0] with n hn hpos
  have hp : (0:ℝ) < 1/n := by positivity
  have hm : r ∈ band (1/n) := by
    rw [band, Set.mem_Ioc, div_lt_iff₀ hp, le_div_iff₀ hp, mul_comm r]
    exact ⟨hn.1, hn.2.le⟩
  unfold integrand
  rw [Set.indicator_of_mem hm]
  rfl

theorem free_integral_limit {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    Tendsto (fun n : ℕ => density Set.univ n t x y) atTop
      (𝓝 ((∫ r, cos (r*(y-x))*exp (-t*(r^2/2))) / (2*π))) := by
  let F (n : ℕ) := integrand (1/n) t (1/n*cell n y-1/n*cell n x)
  have h : Tendsto (fun n => ∫ r, F n r) atTop
      (𝓝 (∫ r, cos (r*(y-x))*exp (-t*(r^2/2)))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun r : ℝ => exp (-(2*t/π^2)*r^2))
      (Eventually.of_forall fun _ => (integrand_measurable _ _ _).aestronglyMeasurable)
      ?_ (integrable_exp_neg_mul_sq (by positivity))
      (ae_of_all _ (integrand_limit t x y))
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact ae_of_all _ (integrand_bound ht.le (by positivity) _)
  refine (h.div_const (2*π)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (inversion ht.le (by positivity) (cell n y) (cell n x)).symm

theorem gaussian_cos {b : ℝ} (hb : 0 < b) (z : ℝ) :
    (∫ r : ℝ, cos (r*z)*exp (-b*r^2)) = √(π/b) * exp (-(z^2)/(4*b)) := by
  have hn : (-(b:ℂ)).re < 0 := by simp [hb]
  let f (r : ℝ) := Complex.exp (-(b:ℂ)*(r:ℂ)^2 + ((z:ℂ)*Complex.I)*r + 0)
  have hi : Integrable f := integrable_cexp_quadratic' hn _ _
  have hq : (∫ r, f r) = ((√(π/b) * exp (-(z^2)/(4*b)) : ℝ) : ℂ) := by
    unfold f
    rw [integral_cexp_quadratic hn, neg_neg, ← integral_gaussian_complex
      (show (0:ℝ) < (b:ℂ).re by simpa using hb)]
    have he (r : ℝ) : Complex.exp (-(b:ℂ)*(r:ℂ)^2) = (exp (-b*r^2) : ℂ) := by
      push_cast
      rfl
    simp_rw [he, integral_complex_ofReal, integral_gaussian]
    rw [Complex.ofReal_mul, Complex.ofReal_exp]
    congr 2
    rw [mul_pow, Complex.I_sq]
    push_cast
    ring
  have he (r : ℝ) : cos (r*z)*exp (-b*r^2) = RCLike.re (f r) := by
    change _ = (f r).re
    unfold f
    rw [show -(b:ℂ)*(r:ℂ)^2 + ((z:ℂ)*Complex.I)*r + 0 =
        ((-b*r^2:ℝ):ℂ) + ((r*z:ℝ):ℂ)*Complex.I by push_cast; ring]
    rw [Complex.exp_re]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
      neg_zero, add_zero, Complex.add_im, Complex.mul_I_im, zero_add]
    ring
  simp_rw [he]
  rw [integral_re hi, hq]
  rfl

theorem free_pointwise {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    Tendsto (fun n : ℕ => density Set.univ n t x y) atTop
      (𝓝 ((√(2*π*t))⁻¹ * exp (-((x-y)^2)/(2*t)))) := by
  have h := free_integral_limit ht x y
  simp_rw [show ∀ r : ℝ, -t*(r^2/2) = -(t/2)*r^2 by intro; ring] at h
  rw [gaussian_cos (by positivity), sub_sq_comm y x, show 4*(t/2)=2*t by ring] at h
  have hs : √(π/(t/2)) * √(2*π*t) = 2*π := by
    rw [← Real.sqrt_mul (by positivity), show π/(t/2)*(2*π*t) = (2*π)^2 by field_simp,
      Real.sqrt_sq (by positivity)]
  have e : √(π/(t/2)) = 2*π / √(2*π*t) :=
    (eq_div_iff (by positivity)).mpr hs
  rw [e] at h
  convert h using 2
  field_simp

theorem killed_pointwise {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    Tendsto (fun n : ℕ => density (box n) n t x y) atTop
      (𝓝 ((√(2*π*t))⁻¹ * exp (-((x-y)^2)/(2*t)))) := by
  have h : Tendsto (fun n : ℕ => density (box n) n t x y - density Set.univ n t x y)
      atTop (𝓝 0) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun n : ℕ => 16*t/(n:ℝ)) atTop (𝓝 0) by
        simpa [div_eq_mul_inv] using mesh_zero.const_mul (16*t))
      (Eventually.of_forall fun _ => dist_nonneg) ?_
    filter_upwards [eventually_ge_atTop 2, tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (2*|y|))] with n hn hy
    rw [Real.dist_eq, sub_zero]
    exact density_loss hn (by linarith) ht.le x
  simpa only [sub_add_cancel, zero_add] using h.add (free_pointwise ht x y)

end Unified.Theory12
