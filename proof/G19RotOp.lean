import G19RotLaw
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

open Shift.Transport (dom)

theorem rotBound (P : Measure Ω) (hr : RotWeight F r) :
    MemLp (zeroExtendField r) ∞ (Gaussian.WalshExp.full P) := by
  apply memLp_top_of_bound hr.pred.measurable_zeroExtend.aestronglyMeasurable 1
  filter_upwards with p
  by_cases hv : 0 ≤ p.1
  · rw [zeroExtendField,ite_eq_left hv,Real.norm_eq_abs]
    exact hr.small _ _ _
  simp [zeroExtendField,hv]

def rotOp (P : Measure Ω) (hr : RotWeight F r) : FieldL2 P →L[ℝ] FieldL2 P :=
  (ContinuousLinearMap.lsmul ℝ ℝ).holderL (Gaussian.WalshExp.full P) ∞ 2 2
    ((rotBound P hr).toLp _)

theorem rotOp_apply (hr : RotWeight F r) (p : PredictableField F H) (l : Global P H) :
    rotOp P hr (l.toLp _) = (rotMul_mem p l hr).toLp _ := by
  apply Lp.ext
  refine ((ContinuousLinearMap.lsmul ℝ ℝ).coeFn_holder (r:=2)
    ((rotBound P hr).toLp _) (l.toLp _)).trans ?_
  filter_upwards [(rotBound P hr).coeFn_toLp,l.coeFn_toLp,(rotMul_mem p l hr).coeFn_toLp]
    with v hv he hh
  rw [hv,he,hh]
  change zeroExtendField r v * zeroExtendField H v = zeroExtendField (rotMul H r) v
  by_cases ht : 0 ≤ v.1 <;> simp [zeroExtendField,ht,rotMul,mul_comm]

def rotExt (W : WhiteNoise P F) : FieldL2 P →L[ℝ] Lp ℝ 2 P :=
  (closureIntegral W).toContinuousLinearMap.comp (dom P F).orthogonalProjectionOnto

theorem rotExt_apply (W : WhiteNoise P F) (p : PredictableField F H) (l : Global P H) :
    rotExt W (l.toLp _) = predictableIntegral W p l := by
  let x : dom P F := ⟨l.toLp _,p.mem_closure l⟩
  change closureIntegral W ((dom P F).orthogonalProjectionOnto x.val) = closureIntegral W x
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self x]

def rotDiff (W B A : WhiteNoise P F) (u : UnitWeights F 2 r z) :
    FieldL2 P →L[ℝ] Lp ℝ 2 P :=
  rotExt A - ((rotExt W).comp (rotOp P (rot_weights u).1) +
    (rotExt B).comp (rotOp P (rot_weights u).2))

theorem rotDiff_iff (W B A : WhiteNoise P F) (u : UnitWeights F 2 r z)
    (p : PredictableField F H) (l : Global P H) :
    l.toLp _ ∈ (rotDiff W B A u).ker ↔
    predictableIntegral A p l = predictableIntegral W (rotMul_pred p (rot_weights u).1)
      (rotMul_mem p l (rot_weights u).1) + predictableIntegral B (rotMul_pred p (rot_weights u).2)
      (rotMul_mem p l (rot_weights u).2) := by
  change rotExt A (l.toLp _) - (rotExt W (rotOp P (rot_weights u).1 (l.toLp _)) +
      rotExt B (rotOp P (rot_weights u).2 (l.toLp _))) = 0 ↔ _
  rw [rotOp_apply (rot_weights u).1 p l,rotOp_apply (rot_weights u).2 p l,rotExt_apply A p l,
      rotExt_apply W (rotMul_pred p (rot_weights u).1) (rotMul_mem p l (rot_weights u).1),
      rotExt_apply B (rotMul_pred p (rot_weights u).2) (rotMul_mem p l (rot_weights u).2),sub_eq_zero]

end SHEUnified.Group19.Triangle
end

#check @SHEUnified.Group19.Triangle.rotBound
#print axioms SHEUnified.Group19.Triangle.rotBound
#check @SHEUnified.Group19.Triangle.rotOp
#print axioms SHEUnified.Group19.Triangle.rotOp
#check @SHEUnified.Group19.Triangle.rotOp_apply
#print axioms SHEUnified.Group19.Triangle.rotOp_apply
#check @SHEUnified.Group19.Triangle.rotExt
#print axioms SHEUnified.Group19.Triangle.rotExt
#check @SHEUnified.Group19.Triangle.rotExt_apply
#print axioms SHEUnified.Group19.Triangle.rotExt_apply
#check @SHEUnified.Group19.Triangle.rotDiff
#print axioms SHEUnified.Group19.Triangle.rotDiff
#check @SHEUnified.Group19.Triangle.rotDiff_iff
#print axioms SHEUnified.Group19.Triangle.rotDiff_iff

