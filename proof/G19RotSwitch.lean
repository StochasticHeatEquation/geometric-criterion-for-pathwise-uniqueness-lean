import G19RotEvent
import G19RotGauss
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

variable {A : Set Ω}

theorem rot_id (F : Filtration ℝ≥0 m) : UnitWeights F 2 (1 : Scalar Ω) 0 := by
  refine ⟨?_,?_,fun t w x => ?_⟩
  · let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    exact measurable_const
  · let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    exact measurable_const
  simp [Real.rpow_two]

def rotSwitch (s : ℝ≥0) (A : Set Ω) (r : Scalar Ω) (a : ℝ) : Scalar Ω :=
  open Classical in
  fun t w x => if (t,w) ∈ Ioi s ×ˢ A then r t w x else a

theorem rotSwitch_pred (p : PredictableField F r) (hA : MeasurableSet[F s] A) (a : ℝ) :
    PredictableField F (rotSwitch s A r a) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have hm := measurableSet_predictable_Ioi_prod (𝓕:=F) (i:=s) hA
  classical
  exact Measurable.ite (measurable_fst (β:=ℝ) hm) p measurable_const

theorem rotSwitch_unit (u : UnitWeights F 2 r z) (hA : MeasurableSet[F s] A) :
    UnitWeights F 2 (rotSwitch s A r 1) (rotSwitch s A z 0) := by
  refine ⟨rotSwitch_pred u.1 hA _,rotSwitch_pred u.2.1 hA _,?_⟩
  intro t w x
  by_cases h : (t,w) ∈ Ioi s ×ˢ A
  · simpa only [rotSwitch,ite_eq_left h] using u.2.2 t w x
  simp only [rotSwitch,ite_eq_right h]
  exact (rot_id F).2.2 t w x

theorem rotValue_id (W B : WhiteNoise P F) (D : NoiseSet) :
    rotValue W B (rot_id F) D =ᵐ[P] W.value D := by
  have e1 : rotHalf W (rot_weights (rot_id F)).1 D = Theory05.Walsh.Noise.obs W D := by
    unfold rotHalf Theory05.Walsh.Noise.obs predictableIntegral
    apply congrArg (closureIntegral W)
    apply Subtype.ext
    refine MemLp.toLp_congr
      (rotMul_mem (mask_pred F D) (global_mask P D) (rot_weights (rot_id F)).1)
      (global_mask P D) (ae_of_all _ fun p => ?_)
    simp [zeroExtendField,rotMul]
  have e2 : rotHalf B (rot_weights (rot_id F)).2 D = 0 := by
    unfold rotHalf predictableIntegral
    rw [← map_zero (closureIntegral B)]
    apply congrArg (closureIntegral B)
    apply Subtype.ext
    change (rotMul_mem (mask_pred F D) (global_mask P D) (rot_weights (rot_id F)).2).toLp _ = 0
    have he : zeroExtendField (rotMul (mask D) (0:Scalar Ω)) = 0 := by
      funext p
      simp [zeroExtendField,rotMul]
    simp [he]
  rw [Theory05.Walsh.Noise.identify] at e1
  unfold rotValue
  rw [e1,e2]
  filter_upwards [(W.secondMoment D).1.coeFn_toLp,Lp.coeFn_zero ℝ 2 P] with w hw he
  unfold Theory05.Walsh.Noise.raw
  rw [he,Pi.zero_apply,add_zero]
  exact hw

theorem rot_switch_eq (W B : WhiteNoise P F) (u : UnitWeights F 2 r z)
    (hA : MeasurableSet[F s] A) (D : NoiseSet) (hD : After s D) :
    ∀ᵐ w ∂P, rotValue W B (rotSwitch_unit u hA) D w =
      (open Classical in if w ∈ A then rotValue W B u D w else W.value D w) := by
  let h := rot_weights (rotSwitch_unit u hA)
  let p := rot_weights u
  let q := rot_weights (rot_id F)
  filter_upwards [rotHalf_event W h.1 p.1 hA D hD (fun w hw t ht x =>
      ite_eq_left (show (t,w) ∈ Ioi s ×ˢ A from ⟨ht,hw⟩)),
    rotHalf_event B h.2 p.2 hA D hD (fun w hw t ht x =>
      ite_eq_left (show (t,w) ∈ Ioi s ×ˢ A from ⟨ht,hw⟩)),
    rotHalf_event W h.1 q.1 hA.compl D hD (fun w hw t _ x =>
      ite_eq_right (show (t,w) ∉ Ioi s ×ˢ A from fun e => hw e.2)),
    rotHalf_event B h.2 q.2 hA.compl D hD (fun w hw t _ x =>
      ite_eq_right (show (t,w) ∉ Ioi s ×ˢ A from fun e => hw e.2)),
    rotValue_id W B D] with w a b c d e
  by_cases hw : w ∈ A
  · rw [ite_eq_left hw]
    exact congrArg₂ (· + ·) (a hw) (b hw)
  rw [ite_eq_right hw,← e]
  exact congrArg₂ (· + ·) (c hw) (d hw)

end SHEUnified.Group19.Triangle
end

#check @SHEUnified.Group19.Triangle.rot_id
#print axioms SHEUnified.Group19.Triangle.rot_id
#check @SHEUnified.Group19.Triangle.rotSwitch
#print axioms SHEUnified.Group19.Triangle.rotSwitch
#check @SHEUnified.Group19.Triangle.rotSwitch_pred
#print axioms SHEUnified.Group19.Triangle.rotSwitch_pred
#check @SHEUnified.Group19.Triangle.rotSwitch_unit
#print axioms SHEUnified.Group19.Triangle.rotSwitch_unit
#check @SHEUnified.Group19.Triangle.rotValue_id
#print axioms SHEUnified.Group19.Triangle.rotValue_id
#check @SHEUnified.Group19.Triangle.rot_switch_eq
#print axioms SHEUnified.Group19.Triangle.rot_switch_eq

