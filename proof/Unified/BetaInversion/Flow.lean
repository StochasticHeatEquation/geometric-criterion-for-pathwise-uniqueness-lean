import Unified.BetaInversion.Polynomial

namespace Unified.BetaInversion
open Set MeasureTheory Filter Function Polynomial
open scoped ENNReal NNReal Topology

theorem flow_denom_pos {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) (s : ℝ) :
    0 < 1-v+v*Real.exp s := add_pos (sub_pos.mpr hv.2) (mul_pos hv.1 (Real.exp_pos s))

theorem flow_range {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) (s : ℝ) :
    flow v s ∈ Ioo (0:ℝ) 1 := by
  unfold flow
  exact ⟨div_pos (mul_pos hv.1 (Real.exp_pos s)) (flow_denom_pos hv s),
    (div_lt_one (flow_denom_pos hv s)).2 (by linarith [hv.2])⟩

theorem flowed_deriv {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) (s : ℝ) (b : ℝ[X]) :
    HasDerivAt (flowed b v) (flowed (D b) v s) s := by
  have hpos := flow_denom_pos hv s
  have hnum := (Real.hasDerivAt_exp s).const_mul v
  have hden := hnum.const_add (1-v)
  have hflow : HasDerivAt (flow v) (flow v s * (1-flow v s)) s := by
    convert hnum.div hden hpos.ne' using 1
    · rfl
    unfold flow
    field_simp [hpos.ne']
  have hweight : HasDerivAt (flowWeight v) (-6 * flow v s * flowWeight v s) s := by
    have hw := (hden.inv hpos.ne').pow 6
    convert hw using 1
    · rfl
    unfold flowWeight flow
    simp only [Nat.cast_ofNat, Pi.inv_apply, inv_pow]
    norm_num only
    field_simp [hpos.ne']
  have hb := (b.hasDerivAt (flow v s)).comp s hflow
  convert hweight.mul hb using 1
  · rfl
  simp only [flowed,D,eval_sub,eval_mul,eval_X,eval_one,eval_C]
  dsimp only [Function.comp_apply]
  ring

theorem flowed_zero (v : ℝ) (b : ℝ[X]) : flowed b v 0 = b.eval v := by
  unfold flowed flowWeight flow
  simp only [Real.exp_zero,mul_one,sub_add_cancel,inv_one,one_pow,div_one,one_mul]

theorem logistic_flow {d Λ z : ℝ} (hd : 0 < d) (hΛ : 0 < Λ) (hz : 0 < z) (s : ℝ) :
    logistic d Λ (z*Real.exp (s/d)) = flow (logistic d Λ z) s := by
  have hp := Real.rpow_pos_of_pos hz d
  have h1 := add_pos hΛ hp
  have h2 := add_pos hΛ (mul_pos hp (Real.exp_pos s))
  have hv := logistic_range (d:=d) hΛ hz
  have hden := flow_denom_pos hv s
  unfold logistic flow
  rw [Real.mul_rpow hz.le (Real.exp_pos _).le, ← Real.exp_mul, div_mul_cancel₀ _ hd.ne']
  unfold logistic at hden
  field_simp [h1.ne',h2.ne',hden.ne']
  ring

theorem omega_flow {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) (s : ℝ) :
    omega (flow v s) = omega v * flowWeight v s := by
  unfold omega flowWeight flow
  have hden := flow_denom_pos hv s
  rw [← mul_pow]
  congr 1
  field_simp [hden.ne']
  ring

theorem omegaB_flow {d Λ z : ℝ} (hd : 0 < d) (hΛ : 0 < Λ) (hz : 0 < z) (b : ℝ[X]) (s : ℝ) :
    omegaB d Λ b (z*Real.exp (s/d)) = omega (logistic d Λ z) * flowed b (logistic d Λ z) s := by
  rw [omegaB, logistic_flow hd hΛ hz, omega_flow (logistic_range hΛ hz), flowed]
  ring

theorem flowed_bound {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) (b : ℝ[X]) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ≥ 0, ‖flowed b v s‖ ≤ M ∧ ‖flowed b v s‖ ≤ M * v⁻¹^6 * Real.exp (-6*s) := by
  have hb : Continuous (fun x : ℝ => b.eval x) := b.continuous
  obtain ⟨M,hM⟩ := (isCompact_Icc : IsCompact (Icc (0:ℝ) 1)).bddAbove_image hb.norm.continuousOn
  refine ⟨max 0 M, le_max_left _ _, ?_⟩
  intro s hs
  have hv' := flow_range hv s
  have hmb : ‖b.eval (flow v s)‖ ≤ max 0 M := le_trans (hM ⟨flow v s,Ioo_subset_Icc_self hv',rfl⟩) (le_max_right _ _)
  have hpos := flow_denom_pos hv s
  have hge : 1 ≤ 1-v+v*Real.exp s := by
    have he : 1 ≤ Real.exp s := by simpa using Real.exp_le_exp.mpr hs
    nlinarith [mul_le_mul_of_nonneg_left he hv.1.le]
  have hge' : v*Real.exp s ≤ 1-v+v*Real.exp s := by linarith [hv.2]
  have hinv : (1-v+v*Real.exp s)⁻¹ ≤ 1 := by simpa using inv_le_inv₀ hpos (by norm_num : (0:ℝ)<1) |>.mpr hge
  have hinv' : (1-v+v*Real.exp s)⁻¹ ≤ (v*Real.exp s)⁻¹ := (inv_le_inv₀ hpos (mul_pos hv.1 (Real.exp_pos s))).mpr hge'
  rw [flowed, norm_mul,flowWeight, Real.norm_of_nonneg (by positivity)]
  constructor
  · calc
      _ ≤ 1^6 * max 0 M := by gcongr
      _ = _ := by norm_num
  · calc
      _ ≤ ((v*Real.exp s)⁻¹)^6 * max 0 M := by gcongr
      _ = _ := by rw [mul_inv_rev, mul_pow, ← Real.exp_neg, ← Real.exp_natCast_mul]; push_cast; ring_nf

theorem flowed_integrable {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) (b : ℝ[X]) : IntegrableOn (flowed b v) (Ioi 0) := by
  obtain ⟨M,hM,h⟩ := flowed_bound hv b
  apply ((integrableOn_exp_mul_Ioi (a:= -6) (by norm_num) 0).const_mul (M*v⁻¹^6)).mono'
  · have hc : Continuous (flowed b v) := continuous_iff_continuousAt.mpr (fun s => (flowed_deriv hv s b).continuousAt)
    exact hc.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact (h s hs.le).2

theorem flowed_tendsto_zero {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) (b : ℝ[X]) :
    Tendsto (flowed b v) atTop (𝓝 0) := by
  obtain ⟨M,hM,h⟩ := flowed_bound hv b
  have hlim : Tendsto (fun s : ℝ => M*v⁻¹^6 * Real.exp (-6*s)) atTop (𝓝 0) := by
    have h1 := Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (by norm_num : (-6:ℝ)<0)).mpr tendsto_id)
    simpa only [← inv_pow, Function.comp_apply, id_eq, neg_mul, mul_zero] using h1.const_mul (M*v⁻¹^6)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hlim.neg) hlim
  · filter_upwards [Ioi_mem_atTop (0:ℝ)] with s hs
    simpa only [inv_pow, neg_mul] using (abs_le.mp (h s hs.le).2).1
  · filter_upwards [Ioi_mem_atTop (0:ℝ)] with s hs
    exact (abs_le.mp (h s hs.le).2).2

end Unified.BetaInversion
