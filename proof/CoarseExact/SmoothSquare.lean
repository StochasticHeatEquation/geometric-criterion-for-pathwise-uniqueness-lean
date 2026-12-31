import CoarseExact.SoftPlus

open Real Filter Set
open scoped Topology ContDiff
noncomputable section
namespace Unified.Laplace30.Coarse.Smooth
set_option maxHeartbeats 1500000

def H (ε R y : ℝ) := plus ε (y-R)^2 + plus ε (-y-R)^2
def H1 (ε R y : ℝ) :=
  2*plus ε (y-R)*plusOne ε (y-R) - 2*plus ε (-y-R)*plusOne ε (-y-R)
def H2 (ε R y : ℝ) :=
  2*(plusOne ε (y-R)^2 + plus ε (y-R)*plusTwo ε (y-R)) +
  2*(plusOne ε (-y-R)^2 + plus ε (-y-R)*plusTwo ε (-y-R))

variable {ε R y : ℝ}

theorem H_smooth (hε : 0 < ε) : ContDiff ℝ ∞ (H ε R) :=
  (((plus_smooth hε).comp (contDiff_id.sub contDiff_const)).pow 2).add
    (((plus_smooth hε).comp (contDiff_id.neg.sub contDiff_const)).pow 2)

theorem H_deriv (hε : 0 < ε) (y : ℝ) : HasDerivAt (H ε R) (H1 ε R y) y := by
  have h₁ := ((plus_deriv hε (y-R)).comp y ((hasDerivAt_id' y).sub_const R)).pow 2
  have h₂ := ((plus_deriv hε (-y-R)).comp y ((hasDerivAt_id' y).neg.sub_const R)).pow 2
  convert h₁.add h₂ using 1
  · rfl
  · simp [H1]
    ring

theorem H1_deriv (hε : 0 < ε) (y : ℝ) : HasDerivAt (H1 ε R) (H2 ε R y) y := by
  have h₁ := (((plus_deriv hε (y-R)).comp y ((hasDerivAt_id' y).sub_const R)).const_mul 2).mul
    ((plusOne_deriv hε (y-R)).comp y ((hasDerivAt_id' y).sub_const R))
  have h₂ := (((plus_deriv hε (-y-R)).comp y ((hasDerivAt_id' y).neg.sub_const R)).const_mul 2).mul
    ((plusOne_deriv hε (-y-R)).comp y ((hasDerivAt_id' y).neg.sub_const R))
  convert h₁.sub h₂ using 1
  · rfl
  · simp [H2]
    ring

theorem H_nonneg (ε R y : ℝ) : 0 ≤ H ε R y := by unfold H; positivity

theorem H1_bound (hε : 0 < ε) (R y : ℝ) : H1 ε R y ^ 2 ≤ 8 * H ε R y := by
  let p := plus ε (y-R)
  let q := plus ε (-y-R)
  let d := plusOne ε (y-R)
  let f := plusOne ε (-y-R)
  have hp : 0 ≤ p := (plus_bounds hε _).1
  have hq : 0 ≤ q := (plus_bounds hε _).1
  have hd : 0 ≤ d ∧ d ≤ 1 := plusOne_bounds hε _
  have hf : 0 ≤ f ∧ f ≤ 1 := plusOne_bounds hε _
  have hpd : (p*d)^2 ≤ p^2 := by
    apply pow_le_pow_left₀ (mul_nonneg hp hd.1) _ 2
    exact (mul_le_mul_of_nonneg_left hd.2 hp).trans_eq (mul_one p)
  have hqf : (q*f)^2 ≤ q^2 := by
    apply pow_le_pow_left₀ (mul_nonneg hq hf.1) _ 2
    exact (mul_le_mul_of_nonneg_left hf.2 hq).trans_eq (mul_one q)
  change (2*p*d-2*q*f)^2 ≤ 8*(p^2+q^2)
  nlinarith [sq_nonneg (p*d+q*f)]

theorem H2_bound (hε : 0 < ε) (R y : ℝ) : 0 ≤ H2 ε R y ∧ H2 ε R y ≤ 6 := by
  have hp := plus_bounds hε (y-R)
  have hq := plus_bounds hε (-y-R)
  have hd := plusOne_bounds hε (y-R)
  have hf := plusOne_bounds hε (-y-R)
  have hpd := plus_mul_second hε (y-R)
  have hqf := plus_mul_second hε (-y-R)
  have hpd0 := mul_nonneg hp.1 (plusTwo_nonneg hε (y-R))
  have hqf0 := mul_nonneg hq.1 (plusTwo_nonneg hε (-y-R))
  have hds := pow_le_pow_left₀ hd.1 hd.2 2
  have hfs := pow_le_pow_left₀ hf.1 hf.2 2
  unfold H2
  constructor <;> nlinarith [sq_nonneg (plusOne ε (y-R)),sq_nonneg (plusOne ε (-y-R))]

theorem H_limit (hR : 0 < R) (y : ℝ) :
    Tendsto (fun n => H (eps n) R y) atTop (𝓝 (square R y)) := by
  have h := ((plus_limit (y-R)).pow 2).add ((plus_limit (-y-R)).pow 2)
  rw [(square_eq hR y).1]
  exact h

theorem p_sign (hR : 0 < R) (hy : |y| ≠ R) :
    ((if 0 < y-R then 1 else 0) : ℝ) +
      (if 0 < -y-R then 1 else 0) = side R y := by
  rcases le_total 0 y with hy0|hy0
  · rw [side,abs_of_nonneg hy0]
    have h : ¬0 < -y-R := by linarith
    by_cases hz : R < y
    · simp [h,hz,sub_pos.mpr hz]
    · simp [h,hz,show ¬0 < y-R by linarith]
  · rw [side,abs_of_nonpos hy0]
    have h : ¬0 < y-R := by linarith
    by_cases hz : R < -y
    · simp [h,hz,sub_pos.mpr hz]
    · simp [h,hz,show ¬0 < -y-R by linarith]

theorem H1_limit (hR : 0 < R) (hy : |y| ≠ R) :
    Tendsto (fun n => H1 (eps n) R y) atTop (𝓝 (2*offset R y)) := by
  have h₁ : y-R ≠ 0 := by
    intro h
    apply hy
    have he : y=R := sub_eq_zero.mp h
    rw [he,abs_of_pos hR]
  have h₂ : -y-R ≠ 0 := by
    intro h
    apply hy
    have he : -y=R := sub_eq_zero.mp h
    rw [abs_of_nonpos (by linarith)]
    exact he
  have h := (((tendsto_const_nhds (x := (2:ℝ))).mul (plus_limit (y-R))).mul
    (plusOne_limit h₁)).sub (((tendsto_const_nhds (x := (2:ℝ))).mul
    (plus_limit (-y-R))).mul (plusOne_limit h₂))
  have he (x : ℝ) : max x 0 * (if 0<x then (1:ℝ) else 0) = max x 0 := by
    by_cases hx : 0<x
    · simp [hx]
    · simp [hx,max_eq_right (le_of_not_gt hx)]
  have hh : 2*max (y-R) 0 * (if 0<y-R then (1:ℝ) else 0) -
      2*max (-y-R) 0 * (if 0< -y-R then (1:ℝ) else 0) = 2*offset R y := by
    rw [mul_assoc,mul_assoc,he,he,offset]
    ring
  simpa only [H1,hh] using h

theorem H2_limit (hR : 0 < R) (hy : |y| ≠ R) :
    Tendsto (fun n => H2 (eps n) R y) atTop (𝓝 (2*side R y)) := by
  have h₁ : y-R ≠ 0 := by
    intro h
    apply hy
    rw [sub_eq_zero.mp h,abs_of_pos hR]
  have h₂ : -y-R ≠ 0 := by
    intro h
    apply hy
    rw [abs_of_nonpos (by linarith)]
    exact sub_eq_zero.mp h
  have hleft := ((tendsto_const_nhds (x:=(2:ℝ))).mul
    (((plusOne_limit h₁).pow 2).add ((plus_limit (y-R)).mul (plusTwo_limit h₁))))
  have hright := ((tendsto_const_nhds (x:=(2:ℝ))).mul
    (((plusOne_limit h₂).pow 2).add ((plus_limit (-y-R)).mul (plusTwo_limit h₂))))
  have he (x : ℝ) : (if 0<x then (1:ℝ) else 0)^2 = (if 0<x then (1:ℝ) else 0) := by
    split <;> norm_num
  have hh := hleft.add hright
  have hval : 2*((if 0<y-R then (1:ℝ) else 0)^2 + max (y-R) 0*0) +
      2*((if 0< -y-R then (1:ℝ) else 0)^2 + max (-y-R) 0*0) = 2*side R y := by
    simp only [mul_zero,add_zero,he,← mul_add,p_sign hR hy]
  rw [hval] at hh
  exact hh

end Unified.Laplace30.Coarse.Smooth
#print axioms Unified.Laplace30.Coarse.Smooth.H_smooth
#print axioms Unified.Laplace30.Coarse.Smooth.H1_deriv
#print axioms Unified.Laplace30.Coarse.Smooth.H1_bound
#print axioms Unified.Laplace30.Coarse.Smooth.H2_bound
#print axioms Unified.Laplace30.Coarse.Smooth.H_limit
#print axioms Unified.Laplace30.Coarse.Smooth.H1_limit
#print axioms Unified.Laplace30.Coarse.Smooth.H2_limit
