import G19RotGlobal
import SheTheorem.WalshStoppedEnergy
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild
open SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open SHEClosed.Actual.Tight SHEClosed.Actual.PathSpace SHEClosed.Actual.Inclusion
open SheTheorem Unified.Stable
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEUnified.Group19.Triangle
open Unified.Gaussian.WalshExp Theory05.Levy
open Theory05.Walsh (mask mask_pred Global)
open Theory05.Walsh.Noise (global_mask After EventLaw)
open scoped symmDiff
universe w
variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W B : WhiteNoise P F}
    {s t : ℝ≥0} {n : ℕ}
variable {r z H K : Scalar Ω}

variable [F.IsComplete P] [F.IsRightContinuous]

theorem rot_stop_mul (τ : Ω → WithTop ℝ≥0) (H r : Scalar Ω) :
    stopField τ (rotMul H r) = rotMul (stopField τ H) r := by
  funext s w x
  simp only [stopField,rotMul]
  split_ifs <;> simp

theorem rot_win_mul (H r : Scalar Ω) (t : ℝ≥0) :
    timeWindow 0 t (rotMul H r) = rotMul (timeWindow 0 t H) r := by
  funext s w x
  simp only [timeWindow,rotMul]
  split_ifs <;> simp

theorem rot_stopped (W : WhiteNoise P F) (hr : RotWeight F r) (p : PredictableField F H)
    (pk : PredictableField F (rotMul H r)) (lk : LocallySquareIntegrable P (rotMul H r))
    (n : ℕ) (t : ℝ≥0) :
    let hp := (p.stopField (p.isStoppingTime_energyStop n)).timeWindow 0 t
    let hl := timeWindow_memLp (p.memLp_energyStop (P:=P) n) 0 t
    stoppedProcess (localIntegral W pk lk) (energyStop H n) t =ᵐ[P]
      ⇑(predictableIntegral W (rotMul_pred hp hr) (rotMul_mem hp hl hr)) := by
  have hs := p.isStoppingTime_energyStop n
  have hm : Global P (stopField (energyStop H n) (rotMul H r)) := by
    rw [rot_stop_mul]
    exact rotMul_mem (p.stopField hs) (p.memLp_energyStop n) hr
  refine (stopped_localIntegral_ae W pk lk hs hm t).trans ?_
  apply EventuallyEq.of_eq
  apply congrArg (fun x : Lp ℝ 2 P => (x : Ω → ℝ))
  unfold integralUpTo predictableIntegral
  apply congrArg (closureIntegral W)
  apply Subtype.ext
  refine MemLp.toLp_congr (timeWindow_memLp hm 0 t)
    (rotMul_mem ((p.stopField hs).timeWindow 0 t) (timeWindow_memLp (p.memLp_energyStop n) 0 t) hr) ?_
  rw [rot_stop_mul,rot_win_mul]

theorem rotation_actual (pair : whitePair W B) (u : UnitWeights F 2 r z) :
    WhiteRotation W B (rotatedWhite pair u) r z := by
  intro H I K ei ek ph pi pk lh li lk
  have ei' : I = rotMul H r := funext fun t => funext fun w => funext fun x => (ei t w x).symm
  have ek' : K = rotMul H z := funext fun t => funext fun w => funext fun x => (ek t w x).symm
  subst I
  subst K
  let X := localIntegral W pi li
  let Y := localIntegral B pk lk
  refine localIntegral_unique (rotatedWhite pair u) ph lh
    (localIntegral_spec (rotatedWhite pair u) ph lh).1
    (Z:=fun t w => X t w + Y t w) ⟨?_,?_⟩
  · intro w
    exact ((localIntegral_spec W pi li).1.1 w).add ((localIntegral_spec B pk lk).1.1 w)
  intro n t
  let hp := (ph.stopField (ph.isStoppingTime_energyStop n)).timeWindow 0 t
  let hl := timeWindow_memLp (ph.memLp_energyStop (P:=P) n) 0 t
  unfold integralUpTo
  rw [rot_global pair u hp hl]
  refine EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm
  filter_upwards [rot_stopped W (rot_weights u).1 ph pi li n t,
    rot_stopped B (rot_weights u).2 ph pk lk n t] with w hw hb
  exact congrArg₂ (· + ·) hw hb

theorem provides_rotation : ProvidesRotation.{w} :=
  fun p u => ⟨rotatedWhite p u,rotation_actual p u⟩

theorem white_critical : FullCouplings.{0} none (1/2) :=
  white_critical_of_rotation provides_rotation

open Unified.Local17.Physical

def white_critical_family : OrderedWeakFamily.{0} none (1/2) := family white_critical

end SHEUnified.Group19.Triangle
end

#check @SHEUnified.Group19.Triangle.rot_stop_mul
#print axioms SHEUnified.Group19.Triangle.rot_stop_mul
#check @SHEUnified.Group19.Triangle.rot_win_mul
#print axioms SHEUnified.Group19.Triangle.rot_win_mul
#check @SHEUnified.Group19.Triangle.rot_stopped
#print axioms SHEUnified.Group19.Triangle.rot_stopped
#check @SHEUnified.Group19.Triangle.rotation_actual
#print axioms SHEUnified.Group19.Triangle.rotation_actual
#check @SHEUnified.Group19.Triangle.provides_rotation
#print axioms SHEUnified.Group19.Triangle.provides_rotation
#check @SHEUnified.Group19.Triangle.white_critical
#print axioms SHEUnified.Group19.Triangle.white_critical
#check @SHEUnified.Group19.Triangle.white_critical_family
#print axioms SHEUnified.Group19.Triangle.white_critical_family

