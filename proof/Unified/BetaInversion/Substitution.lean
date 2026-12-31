import Unified.BetaInversion.Affine

namespace Unified.BetaInversion
open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

noncomputable def T0 (p : ℝ) (B : ℝ → ℝ) (z : ℝ) :=
  (Real.Gamma (1-p))⁻¹ * ∫ y in Ioo 0 1, betaKernel p (1-p) y * B (z/y)

noncomputable def S0 (p : ℝ) (B : ℝ → ℝ) (z : ℝ) :=
  (Real.Gamma p)⁻¹ * ∫ y in Ioo 0 1, (1-y)^(p-1) * (p * B (z/y) - (z/y) * deriv B (z/y))

theorem reciprocal_image {z : ℝ} (hz : 0 < z) :
    (fun w : ℝ => z/w) '' Ioi z = Ioo 0 1 := by
  ext y; constructor
  · rintro ⟨w,hw,rfl⟩
    exact ⟨div_pos hz (hz.trans hw), (div_lt_one (hz.trans hw)).2 hw⟩
  · intro hy
    refine ⟨z/y, ?_, ?_⟩
    · rw [mem_Ioi, lt_div_iff₀ hy.1]
      nlinarith [mul_pos hz (sub_pos.mpr hy.2)]
    · field_simp [hy.1.ne',hz.ne']

theorem reciprocal_injOn {z : ℝ} (hz : 0 < z) :
    InjOn (fun w : ℝ => z/w) (Ioi z) := by
  intro x hx y hy hxy
  dsimp at hxy
  have hx0 := (hz.trans hx).ne'
  have hy0 := (hz.trans hy).ne'
  field_simp [hx0,hy0] at hxy
  exact hxy.symm

theorem reciprocal_deriv {z : ℝ} (hz : 0 < z) :
    ∀ w ∈ Ioi z, HasDerivWithinAt (fun w : ℝ => z/w) (-z/w^2) (Ioi z) w := by
  intro w hw
  have h := (hasDerivAt_const w z).div (hasDerivAt_id w) (hz.trans hw).ne'
  change HasDerivWithinAt ((fun _ : ℝ => z) / id) _ _ _
  simpa [id_eq] using h.hasDerivWithinAt

theorem T0_substitution {p z : ℝ} (hz : 0 < z) (B : ℝ → ℝ) :
    T0 p B z = (Real.Gamma (1-p))⁻¹ * ∫ w in Ioi z, z^p * ((w-z)^(-p) * B w / w) := by
  rw [T0, ← reciprocal_image hz, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi (reciprocal_deriv hz) (reciprocal_injOn hz)]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro w hw
  have hw0 : 0 < w := hz.trans hw
  have hwz : 0 < w-z := sub_pos.mpr hw
  have hzdiv : 0 < z/w := div_pos hz hw0
  have hzdiv1 : z/w < 1 := (div_lt_one hw0).2 hw
  have h1 : 1-z/w = (w-z)/w := by field_simp
  have h2 : z/(z/w)=w := by field_simp
  dsimp only
  rw [smul_eq_mul, abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz.le) (sq_nonneg w)), neg_div, neg_neg, betaKernel, h1, h2,
    show 1-p-1 = -p by ring, Real.div_rpow hz.le hw0.le, Real.div_rpow hwz.le hw0.le]
  have hpz : z^(p-1) * z = z^p := by
    rw [show z^(p-1)*z = z^(p-1)*z^(1:ℝ) by rw [Real.rpow_one], ← Real.rpow_add hz]; congr 1; ring
  have hpw : w^(p-1) * w^(-p) = w⁻¹ := by
    rw [← Real.rpow_add hw0, show p-1 + -p = -1 by ring, Real.rpow_neg_one]
  calc
    _ = (z^(p-1)*z) * ((w-z)^(-p)*B w) / ((w^(p-1)*w^(-p))*w^2) := by ring
    _ = _ := by rw [hpz,hpw]; field_simp

theorem S0_substitution {p z : ℝ} (hz : 0 < z) (B : ℝ → ℝ) :
    S0 p B z = (Real.Gamma p)⁻¹ * ∫ w in Ioi z, z * ((w-z)^(p-1) * (p*B w-w*deriv B w) / w^(p+1)) := by
  rw [S0, ← reciprocal_image hz, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi (reciprocal_deriv hz) (reciprocal_injOn hz)]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro w hw
  have hw0 : 0 < w := hz.trans hw
  have hwz : 0 < w-z := sub_pos.mpr hw
  have h1 : 1-z/w = (w-z)/w := by field_simp
  have h2 : z/(z/w)=w := by field_simp
  dsimp only
  rw [smul_eq_mul, abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz.le) (sq_nonneg w)), neg_div, neg_neg, h1, h2, Real.div_rpow hwz.le hw0.le]
  have hpw : w^(p-1) * w^2 = w^(p+1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hw0]
    congr 1
    ring
  rw [← hpw]
  ring

end Unified.BetaInversion
