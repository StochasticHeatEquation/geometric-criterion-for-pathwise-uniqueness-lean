import Unified.Local16.CountExp
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Two parameter derivatives of the count exponential, with a common
dominator valid for every nonnegative count and bounded random charge. -/
open MeasureTheory Set Filter Topology Real
noncomputable section
namespace Unified.Local16.CountMoment

def term (r x b : ℝ) := exp (r*x - (exp r - 1)*b)

def first (r x b : ℝ) := term r x b * (x - exp r*b)

def second (r x b : ℝ) := term r x b * ((x - exp r*b)^2 - exp r*b)

theorem dterm (r x b : ℝ) : HasDerivAt (fun s => term s x b) (first r x b) r := by
  have hd := (((hasDerivAt_id' r).mul_const x).sub
    (((Real.hasDerivAt_exp r).sub_const 1).mul_const b)).exp
  simpa only [term, first, one_mul,Pi.sub_apply] using hd

theorem dfirst (r x b : ℝ) : HasDerivAt (fun s => first s x b) (second r x b) r := by
  have hd := (dterm r x b).mul (((Real.hasDerivAt_exp r).mul_const b).const_sub x)
  convert hd using 1
  · rfl
  unfold second first
  ring

def envelope (K x : ℝ) := 2 * exp (3*x + (1 + 2*exp 1)*K)

theorem dominate {r x b K : ℝ} (hr : r < 1) (hx : 0 ≤ x) (hb : 0 ≤ b) (hk : b ≤ K) :
    ‖first r x b‖ ≤ envelope K x ∧ ‖second r x b‖ ≤ envelope K x := by
  let y := x + exp 1*K
  have hK := hb.trans hk
  have hy : 0 ≤ y := by unfold y; positivity
  have he : exp r*b ≤ exp 1*K :=
    mul_le_mul (exp_le_exp.mpr hr.le) hk hb (exp_pos _).le
  have he' : exp r*b ≤ y := he.trans (le_add_of_nonneg_left hx)
  have hz : |x - exp r*b| ≤ y := by
    rw [abs_le]
    have hp := mul_nonneg (exp_pos r).le hb
    unfold y
    constructor <;> linarith
  have h₁ : y ≤ exp (2*y) := by linarith [Real.add_one_le_exp (2*y)]
  have h₂ : y^2 ≤ exp (2*y) := by
    rw [two_mul,exp_add,← sq]
    exact pow_le_pow_left₀ hy (by linarith [add_one_le_exp y]) 2
  have ht : term r x b ≤ exp (x+K) := by
    apply exp_le_exp.mpr
    nlinarith [mul_nonneg (exp_pos r).le hb]
  have henv : envelope K x = exp (x+K) * (2 * exp (2*y)) := by
    unfold envelope y
    rw [show 3*x + (1 + 2*exp 1)*K = (x+K) + 2*(x + exp 1*K) by ring,exp_add]
    ring
  have hp : 0 ≤ term r x b := (exp_pos _).le
  rw [henv,first,second,norm_mul,norm_mul,Real.norm_of_nonneg hp,Real.norm_eq_abs,
    Real.norm_eq_abs]
  constructor
  · exact mul_le_mul ht (hz.trans (by linarith)) (abs_nonneg _) (exp_pos _).le
  · refine mul_le_mul ht ?_ (abs_nonneg _) (exp_pos _).le
    have hs := pow_le_pow_left₀ (abs_nonneg _) hz 2
    rw [sq_abs] at hs
    rw [abs_le]
    constructor <;> linarith [sq_nonneg (x-exp r*b),mul_nonneg (exp_pos r).le hb]

end Unified.Local16.CountMoment
