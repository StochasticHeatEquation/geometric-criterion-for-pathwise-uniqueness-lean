import G19RotOp
import G19RotBlock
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
theorem rotMask_before (D : SpatialCell) {q : ℝ≥0} (h : q ≤ s) (w : Ω) (x : ℝ) :
    mask (D.rectangle s t) q w x = 0 := by
  have hv : ((q:ℝ),x) ∉ (D.rectangle s t).carrier :=
    fun hq => (NNReal.coe_le_coe.mpr h).not_gt hq.1.1
  exact indicator_of_notMem hv _

theorem rotBlock_value (W : WhiteNoise P F) (hst : s ≤ t) (hA : MeasurableSet[F s] A)
    (D : SpatialCell) :
    (⇑(predictableIntegral W (rotBlock_pred hA t D) (rotBlock_mem P hst hA D))) =ᵐ[P]
      A.indicator (W.value (D.rectangle s t)) := by
  let R := D.rectangle s t
  have hi := rot_indicator W (rotBlock_pred hA t D) (rotBlock_mem P hst hA D)
    (mask_pred F R) (global_mask P R) hA (rotBlock_mask s t A D) (fun _ h => rotMask_before D h)
  have he : (⇑(predictableIntegral W (mask_pred F R) (global_mask P R))) =ᵐ[P] W.value R := by
    change ⇑(Theory05.Walsh.Noise.obs W R) =ᵐ[P] _
    rw [Theory05.Walsh.Noise.identify]
    exact (W.secondMoment R).1.coeFn_toLp
  refine hi.trans ?_
  filter_upwards [he] with w hw
  by_cases h : w ∈ A
  · simp only [indicator_of_mem h]
    exact hw
  simp [h]

theorem rotBlock_weight (W : WhiteNoise P F) (hr : RotWeight F r)
    (hst : s ≤ t) (hA : MeasurableSet[F s] A) (D : SpatialCell) :
    (⇑(predictableIntegral W (rotMul_pred (rotBlock_pred hA t D) hr)
      (rotMul_mem (rotBlock_pred hA t D) (rotBlock_mem P hst hA D) hr))) =ᵐ[P]
      A.indicator (⇑(rotHalf W hr (D.rectangle s t))) := by
  let R := D.rectangle s t
  refine rot_indicator W (rotMul_pred (rotBlock_pred hA t D) hr)
    (rotMul_mem (rotBlock_pred hA t D) (rotBlock_mem P hst hA D) hr)
    (rotMul_pred (mask_pred F R) hr) (rotMul_mem (mask_pred F R) (global_mask P R) hr)
    hA ?_ ?_
  · intro q w x
    by_cases h : w ∈ A <;> simp [rotMul,rotBlock_mask,R,h]
  intro q h w x
  simp [rotMul,R,rotMask_before D h]

variable [F.IsComplete P]

theorem rotBlock_agree (pair : whitePair W B) (u : UnitWeights F 2 r z) :
    ∀ E ∈ predictableBlocks F, HasIndicator (rotDiff W B (rotatedWhite pair u) u).ker E := by
  intro E hE
  obtain ⟨hm,hf,_⟩ := hasIndicator_block (P:=P) hE
  refine ⟨hm,hf,?_⟩
  rcases hE with ⟨s,t,hst,A,hA,D,rfl⟩
  let l := rotBlock_mem P hst hA D
  let p := rotBlock_pred hA t D
  have he : indicatorConstLp 2 hm hf (1:ℝ) = l.toLp _ := by
    apply Lp.ext
    refine indicatorConstLp_coeFn.trans (EventuallyEq.trans ?_ l.coeFn_toLp.symm)
    exact ae_of_all _ fun v => congrFun (rotBlock_eq s t A D).symm v
  rw [he,rotDiff_iff _ _ _ u p l]
  apply Lp.ext
  refine EventuallyEq.trans (rotBlock_value (rotatedWhite pair u) hst hA D) ?_
  refine EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm
  filter_upwards [rotBlock_weight W (rot_weights u).1 hst hA D,
    rotBlock_weight B (rot_weights u).2 hst hA D] with w hw hb
  rw [Pi.add_apply,hw,hb]
  by_cases ha : w ∈ A
  · simp only [indicator_of_mem ha]
    rfl
  simp [ha]

theorem rot_global (pair : whitePair W B) (u : UnitWeights F 2 r z)
    (p : PredictableField F H) (l : Global P H) :
    predictableIntegral (rotatedWhite pair u) p l =
    predictableIntegral W (rotMul_pred p (rot_weights u).1) (rotMul_mem p l (rot_weights u).1) +
    predictableIntegral B (rotMul_pred p (rot_weights u).2) (rotMul_mem p l (rot_weights u).2) :=
  (rotDiff_iff _ _ _ u p l).mp (Shift.Transport.of_blocks
    (rotDiff W B (rotatedWhite pair u) u).isClosed_ker (rotBlock_agree pair u) p l)

end SHEUnified.Group19.Triangle
end

#check @SHEUnified.Group19.Triangle.rotMask_before
#print axioms SHEUnified.Group19.Triangle.rotMask_before
#check @SHEUnified.Group19.Triangle.rotBlock_value
#print axioms SHEUnified.Group19.Triangle.rotBlock_value
#check @SHEUnified.Group19.Triangle.rotBlock_weight
#print axioms SHEUnified.Group19.Triangle.rotBlock_weight
#check @SHEUnified.Group19.Triangle.rotBlock_agree
#print axioms SHEUnified.Group19.Triangle.rotBlock_agree
#check @SHEUnified.Group19.Triangle.rot_global
#print axioms SHEUnified.Group19.Triangle.rot_global

