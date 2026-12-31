import CoarseExact.SmoothSquare

open Real Filter Set
open scoped Topology ContDiff
noncomputable section
namespace Unified.Laplace30.Coarse.Smooth
set_option maxHeartbeats 1600000

def W (ε K e R s y : ℝ) := K*s^(-e)*exp (-(H ε R y)/(4*s))
def Wy (ε K e R s y : ℝ) := -(H1 ε R y)/(4*s)*W ε K e R s y
def Wyy (ε K e R s y : ℝ) :=
  ((H1 ε R y)^2/(16*s^2)-H2 ε R y/(4*s))*W ε K e R s y
def Ws (ε K e R s y : ℝ) :=
  (-e/s+H ε R y/(4*s^2))*W ε K e R s y

variable {ε K e R s y δ : ℝ}

theorem W_smooth (hε : 0 < ε) : ContDiff ℝ ∞ (W ε K e R s) := by
  unfold W
  exact contDiff_const.mul (((H_smooth (R:=R) hε).neg.div_const _).exp)

theorem W_spatial (hε : 0 < ε) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (W ε K e R s) (Wy ε K e R s y) y := by
  have h := (((H_deriv (R:=R) hε y).neg.div_const (4*s)).exp).const_mul (K*s^(-e))
  apply h.congr_deriv
  unfold Wy W
  simp only [Pi.neg_apply]
  ring

theorem W_spatial_two (hε : 0 < ε) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (Wy ε K e R s) (Wyy ε K e R s y) y := by
  have h := ((H1_deriv (R:=R) hε y).neg.div_const (4*s)).mul
    (W_spatial (K:=K) (e:=e) (R:=R) (y:=y) hε hs)
  apply h.congr_deriv
  unfold Wy Wyy
  simp only [Pi.neg_apply]
  field_simp <;> ring

theorem W_time (hs : 0 < s) : HasDerivAt (fun t => W ε K e R t y) (Ws ε K e R s y) s := by
  have h₁ := ((hasDerivAt_id' s).rpow_const (p := -e) (Or.inl hs.ne')).const_mul K
  have h₂ := ((hasDerivAt_const s (-H ε R y)).div ((hasDerivAt_id' s).const_mul 4)
    (by change 4*s ≠ 0; positivity)).exp
  apply (h₁.mul h₂).congr_deriv
  unfold Ws W
  simp only [Pi.div_apply]
  rw [Real.rpow_sub_one hs.ne']
  field_simp <;> ring

theorem W_nonneg (hk : 0 < K) (hs : 0 < s) : 0 ≤ W ε K e R s y := by
  unfold W
  positivity

theorem W_bound (hk : 0 < K) (he : 0 < e) (hd : 0 < δ) (hs : δ ≤ s) :
    W ε K e R s y ≤ K*δ^(-e) := by
  have hp := hd.trans_le hs
  have hA : K*s^(-e) ≤ K*δ^(-e) := by
    rw [Real.rpow_neg hp.le,Real.rpow_neg hd.le]
    apply mul_le_mul_of_nonneg_left _ hk.le
    exact inv_anti₀ (by positivity) (Real.rpow_le_rpow hd.le hs he.le)
  unfold W
  exact (mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (H_nonneg ε R y)) (by positivity)))).trans hA

theorem H_times_W (hk : 0 < K) (he : 0 < e) (hd : 0 < δ) (hs : δ ≤ s) :
    H ε R y * W ε K e R s y ≤ 4*s*(K*δ^(-e)) := by
  have hs' := hd.trans_le hs
  let q := H ε R y / (4*s)
  have hq : 0 ≤ q := div_nonneg (H_nonneg ε R y) (by positivity)
  have hq' : q * exp (-q) ≤ 1 := by
    calc
      _ ≤ exp q * exp (-q) := mul_le_mul_of_nonneg_right
        (by linarith [Real.add_one_le_exp q]) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  have hA : K*s^(-e) ≤ K*δ^(-e) := by
    rw [Real.rpow_neg hs'.le,Real.rpow_neg hd.le]
    apply mul_le_mul_of_nonneg_left _ hk.le
    exact inv_anti₀ (by positivity) (Real.rpow_le_rpow hd.le hs he.le)
  have hH : H ε R y = 4*s*q := by unfold q; field_simp <;> ring
  calc
    H ε R y * W ε K e R s y = 4*s*(K*s^(-e))*(q*exp (-q)) := by
      unfold W
      rw [show -(H ε R y)/(4*s) = -q by ring]
      nth_rw 1 [hH]
      ring
    _ ≤ 4*s*(K*s^(-e)) := mul_le_of_le_one_right (by positivity) hq'
    _ ≤ 4*s*(K*δ^(-e)) := mul_le_mul_of_nonneg_left hA (by positivity)

theorem W_uniform (hε : 0 < ε) (hk : 0 < K) (he : 0 < e) (hd : 0 < δ) (hs : δ ≤ s) :
    let A := K*δ^(-e)
    ‖W ε K e R s y‖ ≤ A ∧
    ‖Wy ε K e R s y‖ ≤ A/(4*δ)+8*A ∧
    ‖Wyy ε K e R s y‖ ≤ 4*A/δ ∧
    ‖Ws ε K e R s y‖ ≤ (e+1)*A/δ := by
  let A := K*δ^(-e)
  let w := W ε K e R s y
  let h := H ε R y
  let h1 := H1 ε R y
  let h2 := H2 ε R y
  have hs' := hd.trans_le hs
  have hA : 0 ≤ A := by unfold A; positivity
  have hw : 0 ≤ w := W_nonneg hk hs'
  have hB : w ≤ A := W_bound hk he hd hs
  have hH : h*w ≤ 4*s*A := H_times_W hk he hd hs
  have hh := H1_bound hε R y
  have hh2 := H2_bound hε R y
  have hh1w : h1^2*w ≤ 32*s*A := by
    exact (mul_le_mul_of_nonneg_right hh hw).trans (by
      nlinarith [mul_le_mul_of_nonneg_left hH (by norm_num : 0 ≤ (8:ℝ))])
  have h1w : |h1| * w ≤ A+32*s*A := by
    have hle : |h1| ≤ 1+h1^2 := by nlinarith [sq_nonneg (|h1|-1/2),sq_abs h1]
    exact (mul_le_mul_of_nonneg_right hle hw).trans (by nlinarith)
  have hw1 : |-(h1)/(4*s)*w| ≤ A/(4*δ)+8*A := by
    rw [abs_mul,abs_div,abs_neg,abs_of_nonneg hw,abs_of_pos (by positivity : 0<4*s)]
    calc
      _ = |h1| * w/(4*s) := by ring
      _ ≤ (A+32*s*A)/(4*s) := div_le_div_of_nonneg_right h1w (by positivity)
      _ = A/(4*s)+8*A := by field_simp <;> ring
      _ ≤ A/(4*δ)+8*A := add_le_add
        (div_le_div_of_nonneg_left hA (by positivity : 0 < 4*δ) (by linarith : 4*δ ≤ 4*s)) le_rfl
  have hw2 : |(h1^2/(16*s^2)-h2/(4*s))*w| ≤ 4*A/δ := by
    rw [abs_mul,abs_of_nonneg hw]
    refine (mul_le_mul_of_nonneg_right (abs_sub _ _) hw).trans ?_
    rw [abs_of_nonneg (by positivity : 0 ≤ h1^2/(16*s^2)),
      abs_of_nonneg (div_nonneg hh2.1 (by positivity))]
    have hh2w : h2*w ≤ 6*A := mul_le_mul hh2.2 hB hw (by norm_num)
    calc
      _ = h1^2*w/(16*s^2) + h2*w/(4*s) := by ring
      _ ≤ (32*s*A)/(16*s^2) + (6*A)/(4*s) :=
        add_le_add (div_le_div_of_nonneg_right hh1w (by positivity))
          (div_le_div_of_nonneg_right hh2w (by positivity))
      _ ≤ 4*A/s := by
        rw [show (32*s*A)/(16*s^2)+(6*A)/(4*s)= (7/2)*A/s by field_simp <;> ring]
        exact div_le_div_of_nonneg_right (by nlinarith) hs'.le
      _ ≤ 4*A/δ := div_le_div_of_nonneg_left (by positivity) hd hs
  have hwt : |(-e/s+h/(4*s^2))*w| ≤ (e+1)*A/δ := by
    rw [abs_mul,abs_of_nonneg hw]
    refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) hw).trans ?_
    rw [abs_div,abs_neg,abs_of_nonneg he.le,abs_of_pos hs',
      abs_of_nonneg (div_nonneg (H_nonneg ε R y) (by positivity))]
    calc
      _ = e*w/s + h*w/(4*s^2) := by ring
      _ ≤ e*A/s + (4*s*A)/(4*s^2) :=
        add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hB he.le) hs'.le)
          (div_le_div_of_nonneg_right hH (by positivity))
      _ = (e+1)*A/s := by field_simp <;> ring
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hd hs
  exact ⟨(Real.norm_of_nonneg hw).trans_le hB,
    by rw [Real.norm_eq_abs]; exact hw1,
    by rw [Real.norm_eq_abs]; exact hw2,
    by rw [Real.norm_eq_abs]; exact hwt⟩

theorem W_limit (hR : 0 < R) (s y : ℝ) :
    Tendsto (fun n => W (eps n) K e R s y) atTop (𝓝 (V K e R s y)) := by
  have h := (Real.continuous_exp.tendsto _).comp ((H_limit hR y).neg.div_const (4*s))
  exact (tendsto_const_nhds (x:=K*s^(-e))).mul h

theorem Wy_limit (hR : 0 < R) (hs : 0 < s) (hy : |y| ≠ R) :
    Tendsto (fun n => Wy (eps n) K e R s y) atTop (𝓝 (Vy K e R s y)) := by
  have h := ((H1_limit hR hy).neg.div_const (4*s)).mul (W_limit (K:=K) (e:=e) hR s y)
  convert h using 1
  · rfl
  · unfold Vy
    field_simp <;> ring

theorem Wyy_limit (hR : 0 < R) (hs : 0 < s) (hy : |y| ≠ R) :
    Tendsto (fun n => Wyy (eps n) K e R s y) atTop (𝓝 (Vyy K e R s y)) := by
  have h := (((H1_limit hR hy).pow 2).div_const (16*s^2)).sub
    ((H2_limit hR hy).div_const (4*s))
  have hh := h.mul (W_limit (K:=K) (e:=e) hR s y)
  convert hh using 1
  · rfl
  · unfold Vyy
    rw [← (square_eq hR y).2]
    field_simp <;> ring

theorem Ws_limit (hR : 0 < R) (s y : ℝ) :
    Tendsto (fun n => Ws (eps n) K e R s y) atTop (𝓝 (Vs K e R s y)) :=
  ((tendsto_const_nhds.add ((H_limit hR y).div_const (4*s^2))).mul
    (W_limit hR s y))

end Unified.Laplace30.Coarse.Smooth
#print axioms Unified.Laplace30.Coarse.Smooth.W_smooth
#print axioms Unified.Laplace30.Coarse.Smooth.W_spatial_two
#print axioms Unified.Laplace30.Coarse.Smooth.W_time
#print axioms Unified.Laplace30.Coarse.Smooth.W_uniform
#print axioms Unified.Laplace30.Coarse.Smooth.W_limit
#print axioms Unified.Laplace30.Coarse.Smooth.Wyy_limit
#print axioms Unified.Laplace30.Coarse.Smooth.Ws_limit
