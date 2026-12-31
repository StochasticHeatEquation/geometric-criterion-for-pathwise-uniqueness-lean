import DS5R17WeightLaw
import DS5R17Pair

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
open SHEClosed.Actual SHEClosed.Actual.Limit SHEClosed.Actual.Tight
open DotCM DotCM.Canon DotCM.Mix
namespace DS5.WhitePush
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {E : Type*} [n : MeasurableSpace E] (W : WhiteNoise P F)
    (ν : Measure E) [IsProbabilityMeasure ν]

variable [F.IsComplete P] [F.IsRightContinuous]
set_option maxHeartbeats 1700000

theorem changes {B : NoiseSet} {t : ℝ≥0}
    (hb : 0 < volume.real B.carrier) (earlier : ∀ z ∈ B.carrier, z.1 ≤ (t:ℝ))
    {C : Set (Sample W ν)} (mc : MeasurableSet[history W ν t] C) {R : ℝ}
    (bd : ∀ᵐ z ∂(law W ν).restrict C, |score W ν B z| ≤ R) :
    let θ := T W ν (unitCell B)
    let η := T W ν (-unitCell B)
    Nonempty (Change (law W ν) (history W ν) t C η θ) ∧
    Nonempty (Change (law W ν) (history W ν) t (η ⁻¹' C) θ η) := by
  let θ := T W ν (unitCell B)
  let η := T W ν (-unitCell B)
  have mt : Measurable θ := measurable_T W ν _
  have me : Measurable η := measurable_T W ν _
  have left : Function.LeftInverse η θ := T_inverse W ν _
  have right : Function.LeftInverse θ η := inverse_T W ν _
  have ok := exchange W ν B hb ((history W ν).le _ _ mc) bd
  have cost : ((law W ν).restrict (η ⁻¹' C)).map η ≤ (price R:ℝ≥0∞) • law W ν := by
    have h := Measure.map_mono ok.2 me
    change ((law W ν).restrict (η ⁻¹' C)).map η ≤
      ((price R : ℝ≥0∞) • (((law W ν).restrict C).map θ)).map η at h
    rw [Measure.map_smul _ me.aemeasurable,Measure.map_map me mt,
      show η ∘ θ = id from funext left, Measure.map_id] at h
    refine h.trans (Measure.le_iff.mpr fun S hS => ?_)
    rw [Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul]
    exact mul_le_mul_right (Measure.restrict_le_self _) _
  let w := fun z => tilt (score W ν B z)
  have mw : Measurable[history W ν t] w :=
    tilt_meas.comp (((driver W ν).past t B earlier).div_const _)
  have pos : ∀ z, 0 < w z := fun _ => ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  have fin : ∀ z, w z < ∞ := fun _ => ENNReal.ofReal_lt_top
  have law₁ : (law W ν).map θ = (law W ν).withDensity w := image_law W ν B hb
  have law₂ := reverse_image mt me left right (mw.mono ((history W ν).le _) le_rfl)
    pos fin law₁
  refine ⟨⟨from_density mc me mt (past_T W ν _) (past_T W ν _) right left
    (qmp_T W ν _) mw fin law₁ ⟨_,ok.1⟩⟩,⟨?_⟩⟩
  have mw' : Measurable[history W ν t] (fun z => (w (θ z))⁻¹) :=
    (mw.comp (past_T W ν _ t)).inv
  exact from_density (past_T W ν _ t mc) mt me (past_T W ν _) (past_T W ν _)
    left right (qmp_T W ν _) mw' (fun z => ENNReal.inv_lt_top.mpr (pos (θ z)))
    law₂ ⟨_,cost⟩

end DS5.WhitePush
