import Unified.DotTakeover.NG.Tensor
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal
namespace Unified.NG
open Theory09
open _root_.Theory05.Walsh.Grid

def bell (t : ℝ) := Real.exp (-(t^2)/2)
def bellAt (c h x y : ℝ) := bell (Real.sqrt (c/h)*(y-x))

theorem bell_deriv (t : ℝ) : HasDerivAt bell (-(t*bell t)) t := by
  have h := (((hasDerivAt_id' t).pow 2).neg.div_const 2).exp
  convert h using 1
  · rfl
  simp only [bell, Pi.neg_apply, Pi.pow_apply]
  ring

theorem bell2 (t : ℝ) : HasDerivAt (deriv bell) ((t^2-1)*bell t) t := by
  rw [show deriv bell = (fun z => -(z*bell z)) from funext fun z => (bell_deriv z).deriv]
  convert ((hasDerivAt_id' t).mul (bell_deriv t)).neg using 1
  ring

theorem bell_jet : Jet bell 3 := by
  intro t
  have h0 : 0 ≤ bell t := (Real.exp_pos _).le
  have h1 : bell t ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [sq_nonneg t])
  have he : t^2 * bell t ≤ 2 := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (t^2/2)) h0
    have hm : Real.exp (t^2/2) * bell t = 1 := by
      unfold bell
      rw [← Real.exp_add,show t^2/2 + -(t^2)/2 = 0 by ring, Real.exp_zero]
    rw [hm] at h
    linarith
  rw [(bell_deriv t).deriv,(bell2 t).deriv,abs_neg,abs_mul,abs_mul,abs_of_nonneg h0]
  refine ⟨by linarith,?_,?_⟩
  · have hx : |t| ≤ t^2+1 := by
      nlinarith [sq_nonneg (|t|-1),sq_abs t,sq_nonneg t]
    linarith [mul_le_mul_of_nonneg_right hx h0]
  · have hx : |t^2-1| ≤ t^2+1 := by
      exact (abs_sub ..).trans_eq (by rw [abs_of_nonneg (sq_nonneg _),abs_one])
    linarith [mul_le_mul_of_nonneg_right hx h0]

open scoped ContDiff in
theorem Test.bellAt (c h x : ℝ) : Test (NG.bellAt c h x) := by
  let a := Real.sqrt (c/h)
  let g := fun y => a*(y-x)
  have hg (y) : HasDerivAt g a y := by
    simpa [g] using ((hasDerivAt_id' y).sub_const x).const_mul a
  have hd (y) : HasDerivAt (NG.bellAt c h x) (deriv bell (g y) * a) y :=
    ((bell_deriv _).differentiableAt.hasDerivAt).comp y (hg y)
  have hd' (y) : HasDerivAt (deriv (NG.bellAt c h x))
      (deriv (deriv bell) (g y) * a * a) y := by
    rw [show deriv (NG.bellAt c h x) = _ from funext fun t => (hd t).deriv]
    exact (((bell2 _).differentiableAt.hasDerivAt).comp y (hg y)).mul_const a
  refine ⟨?_,3+3*|a| + 3*|a| * |a|,by positivity,fun y => ?_⟩
  · unfold NG.bellAt bell
    fun_prop
  obtain ⟨h₁,h₂,h₃⟩ := bell_jet (g y)
  rw [(hd y).deriv,(hd' y).deriv,abs_mul,abs_mul,abs_mul]
  have h' := mul_le_mul_of_nonneg_right h₂ (abs_nonneg a)
  have h'' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₃ (abs_nonneg a))
    (abs_nonneg a)
  exact ⟨h₁.trans (by linarith [abs_nonneg a,sq_nonneg |a|]),
    h'.trans (by linarith [sq_nonneg |a|]), h''.trans (by linarith [abs_nonneg a])⟩

open scoped ContDiff in
theorem weighted_smooth {K : ℝ → ℝ → ℝ} (hk : SmoothSum K) (h k x : ℝ) :
    SmoothSum (weightedKernel h k x K) := by
  have hw : ContDiff ℝ ∞ (Theory09.weight h k x) := by
    have hu := MildKernel.smooth h x 0
    unfold MildKernel.φ at hu
    rw [sub_zero] at hu
    exact contDiff_const.mul hu
  induction hk with
  | pure f g hf hg kf kg =>
    have he : weightedKernel h k x (fun y z => f y * g z) =
        (fun y z => (Theory09.weight h k x y * f y) * (Theory09.weight h k x z * g z)) := by
      funext y z; unfold weightedKernel; ring
    rw [he]
    exact .pure _ _ (hw.mul hf) (hw.mul hg) kf.mul_left kg.mul_left
  | @add K L _ _ ih ij =>
    have he : weightedKernel h k x (fun y z => K y z + L y z) =
        (fun y z => weightedKernel h k x K y z + weightedKernel h k x L y z) := by
      funext y z; unfold weightedKernel; exact mul_add ..
    rw [he]
    exact .add ih ij

end Unified.NG
