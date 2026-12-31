import R4Stable
import R5Pair
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Unified
open scoped NNReal ENNReal BoundedContinuousFunction
open SHEClosed.Actual SHEClosed.Actual.Tight Unified.Local16 Unified.Local17
namespace DotCM.Fields
open DotCM.Mix Unified.Theory15.AfterCut
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {a γ : ℝ} {X Y Z : Paths.Process Ω} {u v : Paths.Field Ω}

open Unified.Stable Unified.Gaussian Unified.Mild DotCMCompact.SignedMild
variable {α : Stable.Index} [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {D : MarkedPRM α P F} {A : Set Ω} {f : ℝ → ℝ} {I J : ℝ≥0 → Ω → ℝ}

theorem initial_mask (hA : MeasurableSet[F 0] A) {g : Ω × Point → ℝ}
    (hi : Compensated D g I) (hg : ∀ z, z.2.1 ≤ 0 → g z = 0) :
    Compensated D ((A ×ˢ univ).indicator g) (fun t => A.indicator (I t)) := by
  have hp : MarkedPredictable F ((A ×ˢ univ).indicator g) := by
    have he : (A ×ˢ univ).indicator g = (futureSet 0 A).indicator g := by
      ext z
      by_cases hz : z.2.1 ≤ 0
      · simp [indicator,hg z hz]
      · by_cases hw : z.1 ∈ A <;> simp [futureSet,not_le.mp hz,hw]
    rw [he]
    exact hi.predictable.futureSet hA
  refine (compensated_iff hp).mpr ⟨?_,Stable.IsIntegral.mask hi.isIntegral A⟩
  intro t
  filter_upwards [hi.localCost t] with ω hω
  by_cases ha : ω ∈ A
  · simpa [spent,ha] using hω
  simp [spent,ha,Stable.cost]

theorem mark_mask (b : Strong.Fixed a) (hA : MeasurableSet[F 0] A)
    (hi : Compensated D (fun z => markField 1 (amplitude b.scheme γ v) f z.1 z.2) I)
    (hj : Compensated D (fun z => markField 1 (amplitude b.scheme γ u) f z.1 z.2) J) :
    Compensated D (testedMark (coeff A b γ u v) (fun z => f z.2))
      (fun t => A.indicator (fun ω =>
        (I (min 1 t) ω - I (min 0 t) ω) - (J (min 1 t) ω - J (min 0 t) ω))) := by
  have e := (hi.block (show (0:ℝ≥0) ≤ 1 by norm_num)).sub
    (hj.block (show (0:ℝ≥0) ≤ 1 by norm_num))
  have k := initial_mask hA e (fun z hz => by
      simp [timeMarkField,block,not_lt.mpr hz])
  convert k using 1
  funext z
  by_cases hw : z.1 ∈ A <;> by_cases ht : z.2.1 ∈ Ioc (0:ℝ≥0) 1 <;>
    simp [testedMark,testedCoeff,markedSlice,coeff,Tail.mask,slopeTerm,timeMarkField,
      block,hw,ht,mul_sub,sub_mul]

end DotCM.Fields
#check @DotCM.Fields.initial_mask
#print axioms DotCM.Fields.initial_mask
#check @DotCM.Fields.mark_mask
#print axioms DotCM.Fields.mark_mask
