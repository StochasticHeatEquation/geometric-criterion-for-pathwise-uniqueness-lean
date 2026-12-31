import DotLocalizedOrder

/-! Dyadic spatial supports with an eightfold decrease in the remaining time. -/
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped NNReal ENNReal ProbabilityTheory Topology
open Unified Unified.Local16 Unified.Local16.Strong SheTheorem
open G23.JointLaw (Regular WhiteData MarkedData WhiteLaw MarkedLaw whiteRecord white_meas cell)
open Group17.StableArray
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
noncomputable section
namespace DotIntegrals.Localized
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000

def width (R : ℝ) (j : ℕ) : ℝ := R/8 / 2^j
def region (R : ℝ) (j : ℕ) : Set ℝ := {x | |x| ≤ 1 + R/8 - width R j}
def remain (t : Query) (j : ℕ) : ℝ≥0 := t.v / 8^j
def elapsed (t : Query) (j : ℕ) : ℝ≥0 := 7 * remain t (j+1)

theorem region_borel (R : ℝ) (j : ℕ) : MeasurableSet (region R j) :=
  measurableSet_le (continuous_id.abs.measurable) measurable_const

theorem region_zero (R : ℝ) : region R 0 = Icc (-1:ℝ) 1 := by
  ext x
  simp only [region,width,mem_ofPred_eq,pow_zero,div_one,add_sub_cancel_right,abs_le,mem_Icc]

theorem remain_pos (t : Query) (j : ℕ) : 0 < remain t j :=
  div_pos (lt_of_lt_of_le zero_lt_one t.hv) (by positivity)

theorem elapsed_pos (t : Query) (j : ℕ) : 0 < elapsed t j :=
  mul_pos (by norm_num) (remain_pos _ _)

theorem split_time (t : Query) (j : ℕ) : remain t j = elapsed t j + remain t (j+1) := by
  apply NNReal.eq
  simp only [elapsed,remain,NNReal.coe_add,NNReal.coe_mul,NNReal.coe_div,
    NNReal.coe_pow,NNReal.coe_ofNat,pow_succ]
  field_simp
  ring

theorem successive_sep (R : ℝ) (j : ℕ) :
    ∀ x ∈ region R j, ∀ y ∈ (region R (j+1))ᶜ, width R (j+1) ≤ |x-y| := by
  intro x hx y hy
  change |x| ≤ 1 + R/8 - width R j at hx
  change ¬ |y| ≤ 1 + R/8 - width R (j+1) at hy
  have hw : width R j = 2 * width R (j+1) := by
    unfold width
    rw [pow_succ]
    ring
  have hab := abs_sub_abs_le_abs_sub y x
  rw [abs_sub_comm y x] at hab
  linarith only [hx,lt_of_not_ge hy,hw,hab]

theorem final_sep {R : ℝ} (hr : 8 ≤ R) (j : ℕ) :
    ∀ x ∈ region R j, ∀ y ∈ annulus R, width R j ≤ |x-y| := by
  intro x hx y hy
  change |x| ≤ 1 + R/8 - width R j at hx
  have hn := hy.2
  rw [ball,Metric.mem_ball,Real.dist_eq,sub_zero] at hn
  have hab := abs_sub_abs_le_abs_sub y x
  rw [abs_sub_comm y x] at hab
  linarith only [hr,hx,le_of_not_gt hn,hab]

theorem width_nn {R : ℝ} (hr : 8 ≤ R) (j : ℕ) : 0 ≤ width R j := by
  have hp : 0 < R := by linarith
  unfold width
  positivity

theorem time_upper (t : Query) (j : ℕ) :
    (remain t j:ℝ) ≤ 2 / (2^j:ℝ)^3 := by
  have ht : (t.v:ℝ) ≤ 2 := by exact_mod_cast t.hv'
  simp only [remain,NNReal.coe_div,NNReal.coe_pow,NNReal.coe_ofNat]
  rw [← pow_mul, Nat.mul_comm j 3,pow_mul]
  norm_num
  exact div_le_div_of_nonneg_right ht (by positivity)

theorem exponent_bound {s : ℝ≥0} (hs : 0 < s) (R : ℝ) (j : ℕ) {C : ℝ}
    (hc : 0 < C) (hu : (s:ℝ) ≤ C / (2^j:ℝ)^3) :
    -(width R j ^ 2)/(2*(s:ℝ)) ≤ -(R^2*2^j)/(128*C) := by
  have hp := NNReal.coe_pos.mpr hs
  calc
    _ ≤ -(width R j ^ 2)/(2*(C / (2^j:ℝ)^3)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      exact mul_le_mul_of_nonpos_left (mul_le_mul_of_nonneg_left hu (by norm_num))
        (neg_nonpos.mpr (sq_nonneg _))
    _ = _ := by unfold width; field_simp; ring

theorem step_exp (t : Query) (R : ℝ) (j : ℕ) :
    -(width R (j+1) ^ 2)/(2*(elapsed t j:ℝ)) ≤ -(R^2*2^(j+1))/1792 := by
  have hh : (elapsed t j:ℝ) ≤ 14 / (2^(j+1):ℝ)^3 := by
    simp only [elapsed,NNReal.coe_mul,NNReal.coe_ofNat]
    exact (mul_le_mul_of_nonneg_left (time_upper t (j+1))
      (by norm_num : (0:ℝ) ≤ 7)).trans_eq (by ring)
  simpa only [show (128:ℝ)*14=1792 by norm_num] using exponent_bound (elapsed_pos t j) R (j+1) (by norm_num : (0:ℝ)<14) hh

theorem last_exp (t : Query) (R : ℝ) (j : ℕ) :
    -(width R j ^ 2)/(2*(remain t j:ℝ)) ≤ -(R^2*2^j)/256 := by
  simpa only [show (128:ℝ)*2=256 by norm_num] using exponent_bound (remain_pos t j) R j (by norm_num : (0:ℝ)<2) (time_upper t j)

theorem pow_two_bound (j : ℕ) : (j:ℝ)+1 ≤ (2:ℝ)^j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [pow_succ,Nat.cast_succ]
    linarith [Nat.cast_nonneg (α:=ℝ) j]

def ratio (L R : ℝ) := L * Real.exp (-(R^2)/1792)
def tailRate (R : ℝ) (j : ℕ) := 2 * Real.exp (-(R^2*2^j)/1792)

theorem rate_geom {K L : ℝ} (hk : 0 ≤ K) (hl : 0 ≤ L) (R : ℝ) (j : ℕ) :
    K * L^j * tailRate R j ≤ 2*K * ratio L R ^ j := by
  have h : -(R^2*2^j)/1792 ≤ (j:ℝ) * (-(R^2)/1792) := by
    linarith only [mul_le_mul_of_nonneg_left (show (j:ℝ) ≤ 2^j by
      linarith [pow_two_bound j]) (sq_nonneg R)]
  unfold ratio tailRate
  rw [mul_pow,← Real.exp_natCast_mul]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h) (by norm_num : (0:ℝ) ≤ 2))
    (show 0 ≤ K*L^j by positivity)).trans_eq ?_
  ring

def mesh (t : Query) (R K L : ℝ) (hk : 0 ≤ K) (hl : 0 ≤ L)
    (half : ratio L R ≤ 1/2) : Mesh where
  B := region R
  rem := remain t
  wait := elapsed t
  split := split_time t
  borel := region_borel R
  K j := K * L^(j+1)
  q j := tailRate R (j+1)
  τ := 2*K
  r := ratio L R
  hτ := by positivity
  hr := mul_nonneg hl (Real.exp_pos _).le
  half := half
  hk _ := by positivity
  rate j := rate_geom hk hl R (j+1)

end DotIntegrals.Localized
end
