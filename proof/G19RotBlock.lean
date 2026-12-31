import G19RotValue
import G19RotEvent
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

def rotBlock (s t : ℝ≥0) (A : Set Ω) (D : SpatialCell) : Scalar Ω :=
  D.field s t (A.indicator (fun _ => (1:ℝ)))

theorem rotBlock_pred (hA : MeasurableSet[F s] A) (t : ℝ≥0) (D : SpatialCell) :
    PredictableField F (rotBlock s t A D) :=
  D.predictable_field s t (measurable_const.indicator hA)

theorem rotBlock_eq (s t : ℝ≥0) (A : Set Ω) (D : SpatialCell) :
    zeroExtendField (rotBlock s t A D) =
      (predictableBlock s t A D).indicator (fun _ => (1:ℝ)) := by
  funext p
  have h : p.1.toNNReal ∈ Ioc s t ↔ p.1 ∈ Ioc (s:ℝ) (t:ℝ) := by
    rw [mem_Ioc,mem_Ioc,Real.lt_toNNReal_iff_coe_lt,Real.toNNReal_le_iff_le_coe]
  by_cases ht : p.1 ∈ Ioc (s:ℝ) t
  · have hv : 0 ≤ p.1 := s.coe_nonneg.trans ht.1.le
    by_cases hw : p.2.1 ∈ A <;> by_cases hd : p.2.2 ∈ D.carrier <;>
      simp [zeroExtendField,rotBlock,SpatialCell.field,indicator,predictableBlock,h,ht,hv,hw,hd]
  simp [zeroExtendField,rotBlock,SpatialCell.field,indicator,predictableBlock,h,ht]

theorem rotBlock_mem (P : Measure Ω) [IsProbabilityMeasure P] (hst : s ≤ t)
    (hA : MeasurableSet[F s] A) (D : SpatialCell) :
    Global P (rotBlock s t A D) := by
  rw [Global,rotBlock_eq]
  exact predictableBlock_memLp hst hA D

theorem rotBlock_mask (s t : ℝ≥0) (A : Set Ω) (D : SpatialCell)
    (q : ℝ≥0) (w : Ω) (x : ℝ) :
    rotBlock s t A D q w x = A.indicator (fun _ => mask (D.rectangle s t) q w x) w := by
  have h : ((q:ℝ),x) ∈ (D.rectangle s t).carrier ↔ q ∈ Ioc s t ∧ x ∈ D.carrier := by
    simp [SpatialCell.rectangle]
  by_cases hq : q ∈ Ioc s t <;> by_cases hw : w ∈ A <;> by_cases hd : x ∈ D.carrier <;>
    simp [rotBlock,SpatialCell.field,mask,indicator,h,hq,hw,hd]

theorem rot_zero (W : WhiteNoise P F) (p : PredictableField F (0 : Scalar Ω))
    (l : Global P (0 : Scalar Ω)) : predictableIntegral W p l = 0 := by
  unfold predictableIntegral
  rw [← map_zero (closureIntegral W)]
  apply congrArg (closureIntegral W)
  apply Subtype.ext
  change l.toLp _ = 0
  have he : zeroExtendField (0 : Scalar Ω) = 0 := by funext v; simp [zeroExtendField]
  simp [he]

theorem rot_indicator (W : WhiteNoise P F) (ph : PredictableField F H) (lh : Global P H)
    (pk : PredictableField F K) (lk : Global P K) (hA : MeasurableSet[F s] A)
    (he : ∀ q w x, H q w x = A.indicator (fun _ => K q w x) w)
    (hp : ∀ q ≤ s, ∀ w x, K q w x = 0) :
    (⇑(predictableIntegral W ph lh)) =ᵐ[P] A.indicator (⇑(predictableIntegral W pk lk)) := by
  have p0 : PredictableField F (0 : Scalar Ω) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    exact measurable_const
  have l0 : Global P (0 : Scalar Ω) := by
    have h : zeroExtendField (0 : Scalar Ω) = 0 := by funext v; simp [zeroExtendField]
    rw [Global,h]
    exact MemLp.zero
  have x := rot_integral_event W ph lh pk lk hA
    (fun w q hq y => by simp [he,hp q hq]) (fun w hw q _ y => by simp [he,hw])
  have y := rot_integral_event W ph lh p0 l0 hA.compl
    (fun w q hq y => by simp [he,hp q hq])
    (fun w hw q _ y => by simp [he,show w ∉ A from hw])
  rw [rot_zero] at y
  filter_upwards [x,y,Lp.coeFn_zero ℝ 2 P] with w hw hw' hz
  by_cases ha : w ∈ A
  · rw [indicator_of_mem ha,hw ha]
  rw [indicator_of_notMem ha,hw' ha,hz]
  rfl

end SHEUnified.Group19.Triangle
end

#check @SHEUnified.Group19.Triangle.rotBlock
#print axioms SHEUnified.Group19.Triangle.rotBlock
#check @SHEUnified.Group19.Triangle.rotBlock_pred
#print axioms SHEUnified.Group19.Triangle.rotBlock_pred
#check @SHEUnified.Group19.Triangle.rotBlock_eq
#print axioms SHEUnified.Group19.Triangle.rotBlock_eq
#check @SHEUnified.Group19.Triangle.rotBlock_mem
#print axioms SHEUnified.Group19.Triangle.rotBlock_mem
#check @SHEUnified.Group19.Triangle.rotBlock_mask
#print axioms SHEUnified.Group19.Triangle.rotBlock_mask
#check @SHEUnified.Group19.Triangle.rot_zero
#print axioms SHEUnified.Group19.Triangle.rot_zero
#check @SHEUnified.Group19.Triangle.rot_indicator
#print axioms SHEUnified.Group19.Triangle.rot_indicator

