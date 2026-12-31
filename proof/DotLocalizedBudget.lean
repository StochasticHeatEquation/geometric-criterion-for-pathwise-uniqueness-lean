import DotLocalizedStart

/-! An explicit radius absorbs both the coarse comparison cost and the remote tail. -/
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

def budget (U B H R : ℝ) := U * (1+R+Real.exp (B*R^2/H))
def highCost (D c γ A : ℝ) :=
  D * Real.exp (-(c * A^(1-γ))) + Real.exp (-(2*c*A))
def horizon (B γ : ℝ) := max 32 (7168*B/(1-γ))

theorem high_cost_le {D c M x γ T : ℝ} (hd : 0 ≤ D) (hc : 0 < c)
    (hx : T*(1-γ) = 2*x) (ht : 2*x ≤ T)
    (h : M + Real.log (4*(D+1)) ≤ c * Real.exp (2*x)) :
    highCost D c γ (Real.exp T) ≤ (Real.exp (-M)/2)/2 := by
  have he := Real.exp_le_exp.mpr ht
  have hn : -(2*c*Real.exp T) ≤ -(c*Real.exp (2*x)) := by
    linarith only [mul_le_mul_of_nonneg_left he hc.le,mul_pos hc (Real.exp_pos T)]
  have hh : -(c * Real.exp (2*x)) ≤ -M + -Real.log (4*(D+1)) := by linarith only [h]
  unfold highCost
  rw [← Real.exp_mul,hx]
  calc
    _ ≤ (D+1)*Real.exp (-(c * Real.exp (2*x))) := by
      rw [add_mul,one_mul]
      exact add_le_add le_rfl (Real.exp_le_exp.mpr hn)
    _ ≤ (D+1)*Real.exp (-M + -Real.log (4*(D+1))) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hh) (by positivity)
    _ = _ := by
      rw [Real.exp_add,Real.exp_neg (Real.log _),Real.exp_log (by positivity)]
      have hp : 0 < D+1 := by positivity
      field_simp
      ring

theorem budget_le {B H R U D c γ : ℝ} (hH : horizon B γ ≤ H)
    (hg : γ < 1) (hg0 : 0 ≤ γ) (hu : 0 ≤ U) (hd : 0 ≤ D) (hc : 0 < c)
    (hr : 8 ≤ R) (hr' : 7168/(1-γ) ≤ R)
    (hc' : (2*U + Real.log (4*(D+1)))/c ≤ R) :
    R ≤ Real.exp (R^2/3584) ∧
    (highCost D c γ (Real.exp (R^2/3584)) ≤
      (Real.exp (-budget U B H R)/2)/2) := by
  let T := R^2/3584
  let x := T*(1-γ)/2
  have hp : 0 < H := by linarith [(le_max_left 32 (7168*B/(1-γ))).trans hH]
  have hp' : 0 < R := by linarith
  have hγ : 0 < 1-γ := by linarith
  have ht : 0 ≤ T := by unfold T; positivity
  have hx : R ≤ x := by
    have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ hγ).mp hr') hp'.le
    unfold x T
    linarith only [h]
  have he : 1+R ≤ Real.exp x := by linarith only [hx,Real.add_one_le_exp x]
  have hsmall : B*R^2/H ≤ x := by
    have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ hγ).mp
      ((le_max_right 32 _).trans hH)) (sq_nonneg R)
    rw [div_le_iff₀ hp]
    unfold x T
    linarith only [h]
  have hm : budget U B H R ≤ 2*U*Real.exp x := by
    have h := mul_le_mul_of_nonneg_left (add_le_add he (Real.exp_le_exp.mpr hsmall)) hu
    unfold budget
    linarith only [h]
  have ha : 0 ≤ Real.log (4*(D+1)) := Real.log_nonneg (by linarith)
  have hb := (div_le_iff₀ hc).mp hc'
  have hk : 2*U+Real.log (4*(D+1)) ≤ c * Real.exp x := by
    linarith only [hb,mul_le_mul_of_nonneg_right (show R ≤ Real.exp x by linarith only [he]) hc.le]
  have hs : budget U B H R + Real.log (4*(D+1)) ≤ c * Real.exp (2*x) := by
    rw [two_mul,Real.exp_add]
    linarith only [hm,mul_le_mul_of_nonneg_right hk (Real.exp_pos x).le,
      mul_le_mul_of_nonneg_left (show 1 ≤ Real.exp x by linarith only [hr,he]) ha]
  have hxe : T * (1-γ) = 2*x := by unfold x; ring
  have hxx : 2*x ≤ T := by linarith only [hxe,mul_nonneg ht hg0]
  refine ⟨?_,high_cost_le hd hc hxe hxx hs⟩
  have hu' := Real.exp_le_exp.mpr (show x ≤ T by linarith only [hxx,ht])
  exact (show R ≤ Real.exp x by linarith only [he]).trans hu'

theorem ratio_bounds {R K L : ℝ} (ha : 8 ≤ R)
    (h1 : 2*L ≤ R) (h2 : 32*K*L ≤ R) (h3 : R ≤ Real.exp (R^2/3584)) :
    ratio L R ≤ 1/2 ∧ 2*(2*K)*ratio L R ≤ 1/(8*Real.exp (R^2/3584)) := by
  let A := Real.exp (R^2/3584)
  have hp : 0 < A := Real.exp_pos _
  have hA : 1 ≤ A := by linarith only [ha,h3]
  have he : ratio L R = L / (A*A) := by
    unfold ratio A
    rw [← Real.exp_add,show -(R^2)/1792 = -(R^2/3584 + R^2/3584) by ring,
      Real.exp_neg]
    exact (div_eq_mul_inv _ _).symm
  rw [he]
  constructor
  · rw [div_le_iff₀ (by positivity)]
    linarith only [h1,h3,mul_le_mul_of_nonneg_left hA hp.le]
  · change 2*(2*K)*(L/(A*A)) ≤ 1/(8*A)
    field_simp
    linarith only [h2,h3]

end DotIntegrals.Localized
end
