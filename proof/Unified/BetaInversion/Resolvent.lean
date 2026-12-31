import Unified.BetaInversion.Boundary

namespace Unified.BetaInversion
open Set MeasureTheory Filter Function Polynomial
open scoped ENNReal NNReal Topology

theorem decay_image {d : ℝ} (hd : 0 < d) :
    decay d '' Ioi 0 = Ioo 0 1 := by
  ext y; constructor
  · rintro ⟨s,hs,rfl⟩
    exact decay_range hd hs
  · intro hy
    refine ⟨-d * Real.log y, ?_, ?_⟩
    · exact mul_pos_of_neg_of_neg (neg_neg_of_pos hd) (Real.log_neg hy.1 hy.2)
    · unfold decay
      rw [show -(-d*Real.log y)/d=Real.log y by field_simp, Real.exp_log hy.1]

theorem decay_inj {d : ℝ} (hd : 0 < d) : InjOn (decay d) (Ioi 0) := by
  intro s hs t ht h
  have he := Real.exp_injective h
  exact (div_left_inj₀ hd.ne').mp he |> neg_inj.mp

theorem S0_omegaB {p d Λ z : ℝ} (hp : 0 < p) (hp1 : p < 1) (hd : 0 < d) (hΛ : 0 < Λ)
    (hz : 0 < z) (b : ℝ[X]) :
    Real.Gamma p * S0 p (omegaB d Λ b) z = omega (logistic d Λ z) * R p d b (logistic d Λ z) := by
  have hGp := (Real.Gamma_pos_of_pos hp).ne'
  rw [S0, ← mul_assoc, mul_inv_cancel₀ hGp, one_mul, ← decay_image hd,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi (fun s _ => (decay_deriv hd s).hasDerivWithinAt) (decay_inj hd)]
  rw [← weightedFlow_identity hp hp1 hd (logistic_range hΛ hz) b, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  dsimp only
  rw [smul_eq_mul]
  have he := decay_range hd hs
  have harg : z / decay d s = z * Real.exp (s/d) := by
    unfold decay
    rw [neg_div, Real.exp_neg, div_inv_eq_mul]
  have hargpos : 0 < z / decay d s := div_pos hz he.1
  rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr he.1.le) hd.le),
    neg_div, neg_neg, (omegaB_deriv hΛ hargpos b).deriv]
  have hcancel : z/decay d s * (d/(z/decay d s) * omega (logistic d Λ (z/decay d s)) *
    (D b).eval (logistic d Λ (z/decay d s))) = d*omegaB d Λ (D b) (z/decay d s) := by
    unfold omegaB
    field_simp [hargpos.ne',he.1.ne']
  rw [hcancel,harg,omegaB_flow hd hΛ hz,omegaB_flow hd hΛ hz]
  unfold weight
  field_simp [hd.ne']

noncomputable def omegaR (p d Λ : ℝ) (b : ℝ[X]) (z : ℝ) :=
  omega (logistic d Λ z) * R p d b (logistic d Λ z)

theorem T0_congr_positive (p : ℝ) {A B : ℝ → ℝ} (h : ∀ z > 0, A z = B z) {z : ℝ} (hz : 0 < z) :
    T0 p A z = T0 p B z := by
  unfold T0
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro y hy
  dsimp only
  rw [h (z/y) (div_pos hz hy.1)]

theorem T0_const_mul (p a : ℝ) (B : ℝ → ℝ) (z : ℝ) :
    T0 p (fun w => a*B w) z = a*T0 p B z := by
  unfold T0
  have heq : (fun y => betaKernel p (1-p) y * (a*B (z/y))) =
    (fun y => a * (betaKernel p (1-p) y * B (z/y))) := by ext; ring
  rw [heq,integral_const_mul]
  ring

theorem T0_omegaR {p d Λ z : ℝ} (hp : 0 < p) (hp1 : p < 1) (hd : 0 < d) (hΛ : 0 < Λ)
    (hz : 0 < z) (b : ℝ[X]) :
    T0 p (omegaR p d Λ b) z = Real.Gamma p * omegaB d Λ b z := by
  unfold omegaR
  rw [T0_congr_positive p (fun x hx => (S0_omegaB hp hp1 hd hΛ hx b).symm) hz,
    T0_const_mul, T0_S0 hp hp1 hz (omegaB_positiveBounded hΛ b)]

#print axioms S0_omegaB
#print axioms T0_omegaR
end Unified.BetaInversion
