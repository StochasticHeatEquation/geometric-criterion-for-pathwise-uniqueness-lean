import Unified.Laplace30.Derivatives
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Analytic part of coarse-exponential-test-proof. The first space
derivative is continuous at both joins. The second is used off them. -/

open MeasureTheory Filter Set Real
open scoped Topology
noncomputable section
namespace Unified.Laplace30.Coarse

def ramp (x : ℝ) := (max x 0)^2
def offset (R y : ℝ) := max (y-R) 0 - max (-y-R) 0
def square (R y : ℝ) := (max (|y|-R) 0)^2
def V (K e R s y : ℝ) := K * s^(-e) * exp (-(square R y) / (4*s))
def Vy (K e R s y : ℝ) := (-offset R y / (2*s)) * V K e R s y
def side (R y : ℝ) := if R < |y| then (1:ℝ) else 0
def Vyy (K e R s y : ℝ) :=
  (-side R y / (2*s) + square R y / (4*s^2)) * V K e R s y
def Vs (K e R s y : ℝ) :=
  (-e/s + square R y / (4*s^2)) * V K e R s y
def heat (K e R s y : ℝ) :=
  (-e/s + side R y / (4*s) + square R y / (8*s^2)) * V K e R s y

theorem ramp_deriv (x : ℝ) : HasDerivAt ramp (2 * max x 0) x := by
  have hs (t : ℝ) : HasDerivAt (fun y : ℝ => y^2) (2*t) t := by
    simpa using! (hasDerivAt_id' t).pow 2
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [max_eq_right hx.le, mul_zero]
    apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hx] with y hy
    simp [ramp,max_eq_right hy.le]
  · have hl : HasDerivWithinAt ramp 0 (Iic 0) 0 := by
      refine (hasDerivAt_const (0:ℝ) (0:ℝ)).hasDerivWithinAt.congr ?_ (by simp [ramp])
      intro y hy
      simp [ramp,max_eq_right (show y ≤ 0 from hy)]
    have hr : HasDerivWithinAt ramp 0 (Ici 0) 0 := by
      have h := hs 0
      rw [mul_zero] at h
      refine h.hasDerivWithinAt.congr ?_ (by simp [ramp])
      intro y hy
      simp [ramp,max_eq_left (show 0 ≤ y from hy)]
    rw [max_self,mul_zero]
    exact (hl.union hr).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)
  · rw [max_eq_left hx.le]
    apply (hs _).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hx] with y hy
    exact congrArg (fun t : ℝ => t^2) (max_eq_left hy.le)

variable {K e R s y : ℝ}

theorem square_eq (hR : 0 < R) (y : ℝ) :
    square R y = ramp (y-R) + ramp (-y-R) ∧ (offset R y)^2 = square R y := by
  rcases le_total 0 y with hy | hy
  · simp [square,ramp,offset,abs_of_nonneg hy,max_eq_right (show -y-R ≤ 0 by linarith)]
  · simp [square,ramp,offset,abs_of_nonpos hy,max_eq_right (show y-R ≤ 0 by linarith)]

theorem square_deriv (hR : 0 < R) (y : ℝ) : HasDerivAt (square R) (2 * offset R y) y := by
  have eq : square R = fun z => ramp (z-R) + ramp (-z-R) :=
    funext fun z => (square_eq hR z).1
  rw [eq]
  have h₁ := (ramp_deriv (y-R)).comp y ((hasDerivAt_id' y).sub_const R)
  have h₂ := (ramp_deriv (-y-R)).comp y ((hasDerivAt_id' y).neg.sub_const R)
  exact (h₁.add h₂).congr_deriv (by unfold offset; ring)

theorem offset_deriv (hR : 0 < R) (hy : |y| ≠ R) : HasDerivAt (offset R) (side R y) y := by
  rcases lt_or_gt_of_ne hy with h | h
  · rw [side,if_neg h.not_gt]
    apply (hasDerivAt_const y (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds h)] with z hz
    obtain ⟨hz₁,hz₂⟩ := abs_lt.mp hz
    simp [offset,max_eq_right (show z-R ≤ 0 by linarith),max_eq_right (show -z-R ≤ 0 by linarith)]
  · rw [side,if_pos h]
    rcases le_total 0 y with hy0 | hy0
    · have h' : R < y := by rwa [abs_of_nonneg hy0] at h
      apply ((hasDerivAt_id' y).sub_const R).congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds h'] with z hz
      simp [offset,max_eq_left (show 0 ≤ z-R by linarith),max_eq_right (show -z-R ≤ 0 by linarith)]
    · have hneg : y < -R := by rw [abs_of_nonpos hy0] at h; linarith
      apply ((hasDerivAt_id' y).add_const R).congr_of_eventuallyEq
      filter_upwards [gt_mem_nhds hneg] with z hz
      rw [offset,max_eq_right (show z-R ≤ 0 by linarith),max_eq_left (show 0 ≤ -z-R by linarith)]
      ring

theorem space_deriv (hR : 0 < R) (hs : 0 < s) : HasDerivAt (V K e R s) (Vy K e R s y) y := by
  have h := (((square_deriv hR y).neg.div_const (4*s)).exp).const_mul (K*s^(-e))
  apply h.congr_deriv
  unfold Vy V
  simp only [Pi.neg_apply]
  field_simp <;> ring

theorem space_continuous (K e R s : ℝ) : Continuous (Vy K e R s) := by
  unfold Vy offset V square
  fun_prop

theorem second_space_deriv (hR : 0 < R) (hs : 0 < s) (hy : |y| ≠ R) :
    HasDerivAt (Vy K e R s) (Vyy K e R s y) y := by
  have h := ((offset_deriv hR hy).neg.div_const (2*s)).mul
    (space_deriv (K := K) (e := e) (s := s) (y := y) hR hs)
  apply h.congr_deriv
  unfold Vy Vyy
  simp only [Pi.neg_apply]
  rw [← (square_eq hR y).2]
  field_simp <;> ring

theorem time_deriv (hs : 0 < s) : HasDerivAt (fun t => V K e R t y) (Vs K e R s y) s := by
  have h₁ := ((hasDerivAt_id' s).rpow_const (p := -e) (Or.inl hs.ne')).const_mul K
  have h₂ := ((hasDerivAt_const s (-square R y)).div ((hasDerivAt_id' s).const_mul 4)
    (by change 4*s ≠ 0; positivity)).exp
  apply (h₁.mul h₂).congr_deriv
  unfold Vs V
  simp only [Pi.div_apply]
  rw [Real.rpow_sub_one hs.ne']
  field_simp <;> ring

theorem generator (hR : 0 < R) (hs : 0 < s) (hy : |y| ≠ R) :
    deriv (fun t => V K e R t y) s - (1/2)*deriv (deriv (V K e R s)) y = heat K e R s y := by
  have h : deriv (V K e R s) = Vy K e R s := funext fun _ => (space_deriv hR hs).deriv
  rw [h, (time_deriv hs).deriv, (second_space_deriv hR hs hy).deriv]
  unfold heat Vs Vyy
  ring

theorem V_pos (hK : 0 < K) (hs : 0 < s) : 0 < V K e R s y :=
  mul_pos (mul_pos hK (Real.rpow_pos_of_pos hs _)) (exp_pos _)

theorem heat_far (hK : 0 < K) (he : 0 < e) (hs : 0 < s) (hs' : s ≤ 3)
    (hy : R + Real.sqrt (24*e) ≤ |y|) : 0 ≤ heat K e R s y := by
  have ht := Real.sqrt_nonneg (24*e)
  have h : 8*e*s ≤ square R y := by
    have hb : Real.sqrt (24*e) ≤ max (|y|-R) 0 := (by linarith : Real.sqrt (24*e) ≤ |y|-R).trans
      (le_max_left ..)
    unfold square
    nlinarith [pow_le_pow_left₀ ht hb 2,Real.sq_sqrt (show 0 ≤ 24*e by positivity)]
  have hz : 0 ≤ side R y := by unfold side; split <;> norm_num
  refine mul_nonneg ?_ (V_pos hK hs).le
  have hq : e/s ≤ square R y / (8*s^2) := by
    rw [div_le_div_iff₀ hs (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right h hs.le]
  rw [neg_div]
  linarith [div_nonneg hz (show 0 ≤ 4*s by positivity)]

theorem no_join_mass (R : ℝ) : ∀ᵐ y : ℝ, |y| ≠ R := by
  have hn (a : ℝ) : ∀ᵐ y : ℝ, y ≠ a := by simp [ae_iff]
  filter_upwards [hn R,hn (-R)]
    with y hy hy' he
  rcases le_total 0 y with h | h
  · exact hy ((abs_of_nonneg h).symm.trans he)
  · exact hy' (by rw [abs_of_nonpos h] at he; linarith)

end Unified.Laplace30.Coarse
