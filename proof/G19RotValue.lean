import G19RotLimit
import Unified.Theory05.NoiseIdentify
import Unified.RenewWalshTerminal
import Unified.RenewWalshDensity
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

structure RotWeight (F : Filtration ℝ≥0 m) (r : Scalar Ω) : Prop where
  pred : PredictableField F r
  small : ∀ t w x, |r t w x| ≤ 1

theorem rot_weights (u : UnitWeights F 2 r z) : RotWeight F r ∧ RotWeight F z := by
  have h (t w x) : |r t w x| ≤ 1 ∧ |z t w x| ≤ 1 := by
    obtain ⟨hr,hz,e⟩ := u.2.2 t w x
    rw [Real.rpow_two,Real.rpow_two] at e
    rw [abs_of_nonneg hr,abs_of_nonneg hz]
    constructor <;> nlinarith [sq_nonneg (r t w x),sq_nonneg (z t w x)]
  exact ⟨⟨u.1,fun t w x => (h t w x).1⟩,⟨u.2.1,fun t w x => (h t w x).2⟩⟩

def rotMul (H r : Scalar Ω) : Scalar Ω := fun t w x => H t w x * r t w x

theorem rotMul_pred (p : PredictableField F H) (h : RotWeight F r) :
    PredictableField F (rotMul H r) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  exact Measurable.mul p h.pred

theorem rotMul_mem (p : PredictableField F H) (l : Global P H) (h : RotWeight F r) :
    Global P (rotMul H r) := by
  apply l.mono (rotMul_pred p h).measurable_zeroExtend.aestronglyMeasurable
  refine ae_of_all _ fun v => ?_
  by_cases hv : 0 ≤ v.1
  · simp only [zeroExtendField,ite_eq_left hv,rotMul,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (h.small _ _ _)
  simp [zeroExtendField,hv]

def rotHalf (W : WhiteNoise P F) (h : RotWeight F r) (A : NoiseSet) : Lp ℝ 2 P :=
  predictableIntegral W (rotMul_pred (mask_pred F A) h)
    (rotMul_mem (mask_pred F A) (global_mask P A) h)

def rotValue (W B : WhiteNoise P F) (u : UnitWeights F 2 r z) (A : NoiseSet) (w : Ω) :=
  rotHalf W (rot_weights u).1 A w + rotHalf B (rot_weights u).2 A w

theorem rotValue_meas (W B : WhiteNoise P F) (u : UnitWeights F 2 r z) (A : NoiseSet) :
    Measurable (rotValue W B u A) :=
  (Lp.stronglyMeasurable _).measurable.add (Lp.stronglyMeasurable _).measurable

theorem rot_time_eq (W : WhiteNoise P F) (p : PredictableField F H) (l : Global P H)
    (t : ℝ≥0) (ht : ∀ u, t < u → ∀ w x, H u w x = 0) :
    integralUpTo W p l t = predictableIntegral W p l := by
  unfold integralUpTo predictableIntegral
  apply congrArg (closureIntegral W)
  apply Subtype.ext
  refine MemLp.toLp_congr (timeWindow_memLp l 0 t) l ?_
  have hn : ∀ᵐ v ∂(volume.prod (P.prod volume)), v ∉ ({(0:ℝ)} ×ˢ (univ : Set (Ω × ℝ))) := by
    rw [ae_iff]; simpa only [not_not,Set.ofPred_mem_eq] using fieldMeasure_timeSlice P 0
  filter_upwards [hn] with v hv
  have hne : v.1 ≠ 0 := by simpa using hv
  rcases lt_or_gt_of_ne hne with hx|hx
  · simp [zeroExtendField,hx.not_ge]
  have hp := Real.toNNReal_pos.mpr hx
  by_cases hl : v.1.toNNReal ≤ t
  · simp [zeroExtendField,timeWindow,hp,hl]
  simp [zeroExtendField,timeWindow,hl,ht _ (lt_of_not_ge hl)]

theorem rotHalf_past [F.IsComplete P] (W : WhiteNoise P F) (h : RotWeight F r)
    (t : ℝ≥0) (A : NoiseSet) (ht : ∀ v ∈ A.carrier, v.1 ≤ (t:ℝ)) :
    Measurable[F t] (rotHalf W h A : Ω → ℝ) := by
  let p := rotMul_pred (mask_pred F A) h
  let l := rotMul_mem (mask_pred F A) (global_mask P A) h
  have he : integralUpTo W p l t = rotHalf W h A := by
    refine rot_time_eq W p l t ?_
    intro s hs w x
    have hn : ((s:ℝ),x) ∉ A.carrier := fun hm => hs.not_ge (NNReal.coe_le_coe.mp (ht _ hm))
    simp [rotMul,mask,hn]
  have hm := integralUpTo_aestronglyMeasurable W p l t
  rw [he] at hm
  intro S hS
  have hv : (⇑(rotHalf W h A)) ⁻¹' S =ᵐ[P] (hm.mk _) ⁻¹' S :=
    hm.ae_eq_mk.mono fun w hw => by simp only [Set.mem_preimage,hw]
  exact ((hm.stronglyMeasurable_mk.measurable hS).symmDiff (Filtration.IsComplete.measurableSet_of_null
    (measure_symmDiff_eq_zero_iff.mpr hv.symm) t)).congr (symmDiff_symmDiff_cancel_left _ _)

end SHEUnified.Group19.Triangle
end

#check @SHEUnified.Group19.Triangle.RotWeight
#print axioms SHEUnified.Group19.Triangle.RotWeight
#check @SHEUnified.Group19.Triangle.rot_weights
#print axioms SHEUnified.Group19.Triangle.rot_weights
#check @SHEUnified.Group19.Triangle.rotMul
#print axioms SHEUnified.Group19.Triangle.rotMul
#check @SHEUnified.Group19.Triangle.rotMul_pred
#print axioms SHEUnified.Group19.Triangle.rotMul_pred
#check @SHEUnified.Group19.Triangle.rotMul_mem
#print axioms SHEUnified.Group19.Triangle.rotMul_mem
#check @SHEUnified.Group19.Triangle.rotHalf
#print axioms SHEUnified.Group19.Triangle.rotHalf
#check @SHEUnified.Group19.Triangle.rotValue
#print axioms SHEUnified.Group19.Triangle.rotValue
#check @SHEUnified.Group19.Triangle.rotValue_meas
#print axioms SHEUnified.Group19.Triangle.rotValue_meas
#check @SHEUnified.Group19.Triangle.rot_time_eq
#print axioms SHEUnified.Group19.Triangle.rot_time_eq
#check @SHEUnified.Group19.Triangle.rotHalf_past
#print axioms SHEUnified.Group19.Triangle.rotHalf_past

