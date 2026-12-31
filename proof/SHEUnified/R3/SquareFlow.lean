import SHEUnified.R3.SquareRates
import Unified.Theory14.KilledBalance

open MeasureTheory Set Unified.Theory14 Unified.Theory14.Dual
open Unified.Theory14.Candidates
open scoped NNReal
noncomputable section
namespace SHEUnified.R3

variable {D : Finset ℤ} (L : Model D)

theorem discount_continuous : Continuous (discount L) :=
  Real.continuous_exp.comp (continuous_const.mul continuous_id)

theorem square_mass_continuous : Continuous (mass L) :=
  continuous_const.mul (continuous_finsetSum D (fun i _ => continuous_apply i))

theorem charge_continuous : Continuous (squareCharge L) := by
  have hr : Continuous (totalRate L) := by
    apply continuous_finsetSum D
    intro i _
    exact continuous_const.mul ((continuous_apply i).rpow_const
      (fun _ => Or.inr (zero_le_one.trans L.hα.le)))
  exact (((continuous_const.mul (square_mass_continuous L)).mul
    continuous_const).add continuous_const).mul hr

def squareSlope (r : ℝ) (x : Profile) : ℝ :=
  discount L r * (2 * mass L x * (L.l * ∑ i ∈ D, rawDrift L x i) -
    squareCost L * mass L x ^ 2)

/-- Discounted square along a deterministic segment started at s. -/
theorem square_derivative (s : ℝ) (x : Profile) {r : ℝ} (hr : s < r) :
    HasDerivAt (fun u : ℝ => discount L u * mass L (Killed.move L (u-s).toNNReal x) ^ 2)
      (squareSlope L r (Killed.move L (r-s).toNNReal x)) r := by
  let X (u : ℝ) := Killed.move L (u-s).toNNReal x
  have hi (i : ℤ) (h : i ∈ D) :
      HasDerivAt (fun u => X u i) (rawDrift L (X r) i) r := by
    have hsub : HasDerivAt (fun u : ℝ => u-s) 1 r := (hasDerivAt_id' r).sub_const s
    simpa only [Function.comp_def,mul_one] using
      (Killed.derivative L x i h (r-s) (sub_pos.mpr hr)).comp r hsub
  have hm : HasDerivAt (fun u => mass L (X u)) (L.l * ∑ i ∈ D, rawDrift L (X r) i) r :=
    (HasDerivAt.fun_sum (A := fun i u => X u i) hi).const_mul L.l
  have hd : HasDerivAt (discount L) (discount L r * (-squareCost L)) r :=
    (hasDerivAt_const_mul (x := r) (-squareCost L)).exp
  have hs : HasDerivAt (fun u => mass L (X u) ^ 2)
      (2 * mass L (X r) * (L.l * ∑ i ∈ D, rawDrift L (X r) i)) r := by
    simpa only [Nat.cast_ofNat,show 2 - 1 = (1 : ℕ) from rfl,pow_one] using hm.fun_pow 2
  change HasDerivAt (fun u => discount L u * mass L (X u) ^ 2) (squareSlope L r (X r)) r
  unfold squareSlope
  convert hd.fun_mul hs using 1
  ring

/-- One deterministic segment, including its pre-jump right endpoint.
The exponential integrating factor implements Gronwall before expectation. -/
theorem square_flow (hα : L.α = 2)
    (hκ : Integrable (fun z : ℝ => z ^ 2) (L.κ.restrict (Ioi 0)))
    {s t : ℝ≥0} (hst : s ≤ t) (x : Profile) (hx : Nonneg D x) :
    discount L t * mass L (Killed.move L (t-s) x) ^ 2 +
      (∫ r in (s : ℝ)..(t : ℝ), discount L r *
        squareCharge L (Killed.move L (r-s).toNNReal x)) ≤
      discount L s * mass L x ^ 2 := by
  let X (r : ℝ) := Killed.move L (r-s).toNNReal x
  have hc : Continuous X :=
    (Killed.move_cont L x).comp (continuous_real_toNNReal.comp (continuous_id.sub continuous_const))
  have hm := (square_mass_continuous L).comp hc
  have hsum : Continuous (fun r => ∑ i ∈ D, rawDrift L (X r) i) :=
    continuous_finsetSum D fun i _ => (Killed.raw_cont L i).comp hc
  have hd : Continuous (fun r => squareSlope L r (X r)) :=
    (discount_continuous L).mul (((continuous_const.mul hm).mul
      (continuous_const.mul hsum)).sub (continuous_const.mul (hm.pow 2)))
  have hg : Continuous (fun r => discount L r * squareCharge L (X r)) :=
    (discount_continuous L).mul ((charge_continuous L).comp hc)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := fun r => discount L r * mass L (X r) ^ 2)
    (f' := fun r => squareSlope L r (X r)) (NNReal.coe_le_coe.mpr hst)
    ((discount_continuous L).mul (hm.pow 2)).continuousOn
    (fun _ hu => square_derivative L s x hu.1) (hd.intervalIntegrable _ _)
  have hj : (∫ r in (s : ℝ)..(t : ℝ), squareSlope L r (X r)) ≤
      ∫ r in (s : ℝ)..(t : ℝ), -(discount L r * squareCharge L (X r)) := by
    apply intervalIntegral.integral_mono_on (NNReal.coe_le_coe.mpr hst)
      (hd.intervalIntegrable _ _) (hg.neg.intervalIntegrable _ _)
    intro r _
    change squareSlope L r (X r) ≤ -(discount L r * squareCharge L (X r))
    rw [squareSlope,← mul_neg]
    exact mul_le_mul_of_nonneg_left (square_generator_le L hα hκ
      (Killed.move_pos L _ x)) (Real.exp_pos _).le
  have hs : X s = x := by simp [X,Killed.move_zero L x hx]
  have ht : X t = Killed.move L (t-s) x := by
    unfold X
    rw [← NNReal.coe_sub hst,Real.toNNReal_coe]
  rw [h,ht,hs,intervalIntegral.integral_neg] at hj
  change _ + (∫ r in (s : ℝ)..(t : ℝ), discount L r * squareCharge L (X r)) ≤ _
  linarith only [hj]

end SHEUnified.R3
