import Unified.L15Boundary.CanonicalDensity
import Unified.L15Boundary.CanonicalPast
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified
open scoped NNReal ENNReal RealInnerProductSpace ProbabilityTheory
open SHEClosed.Actual SHEClosed.Actual.Limit SHEClosed.Actual.Tight
open DotCM DotCM.Canon DotCM.Mix
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open Unified.Local16 Unified.Local16.Strong
open DS5.Grid
namespace SHEUnified.PairFive.Separate.Canonical
universe u v w
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {E : Type v} [n : MeasurableSpace E]
  (W : WhiteNoise P F) (ν : Measure E) [IsProbabilityMeasure ν]
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 560

/-- The same cap works for inverse transport on the image of the cut. -/
theorem inverse_cap (B : NoiseSet) (hb : 0 < volume.real B.carrier)
    {S : Set (Sample W ν)} (hs : MeasurableSet S) {R : ℝ}
    (clip : ∀ᵐ z ∂law W ν, z ∈ S → |readCell W ν B z| ≤ R) :
    (law W ν).restrict (T W ν (-unitCell B) ⁻¹' S) ≤
      (densityCap R : ℝ≥0∞) • ((law W ν).restrict S).map (T W ν (unitCell B)) := by
  let θ := T W ν (unitCell B)
  let η := T W ν (-unitCell B)
  let D := η ⁻¹' S
  let Z := readCell W ν B
  have md : MeasurableSet D := measurable_T W ν _ hs
  have left : Function.LeftInverse η θ := T_inverse W ν _
  have right : Function.RightInverse η θ := by
    have inv := T_inverse W ν (-unitCell B)
    rw [neg_neg] at inv
    exact inv
  have pre : θ ⁻¹' D = S := by ext z; change η (θ z) ∈ S ↔ z ∈ S; rw [left z]
  have eq : ((law W ν).restrict S).map θ =
      ((law W ν).restrict D).withDensity (Mix.tilt ∘ Z) := by
    rw [← restrict_withDensity md]
    have image : (law W ν).map θ = (law W ν).withDensity (Mix.tilt ∘ Z) := cell_image W ν B hb
    rw [← image,Measure.restrict_map (show Measurable θ from measurable_T W ν _) md,pre]
  have low : ∀ᵐ z ∂(law W ν).restrict D, 1 ≤ (densityCap R : ℝ≥0∞) * Mix.tilt (Z z) := by
    filter_upwards [ae_restrict_mem md,ae_restrict_of_ae ((qmp_T W ν (-unitCell B)).ae clip)]
      with z hz hc
    have add : Z (θ (η z)) = Z (η z) + 1 := unit_add B hb _
    rw [right z] at add
    have bound : |Z (η z)| ≤ R := hc hz
    rw [ENNReal.coe_nnreal_eq,Mix.tilt,← ENNReal.ofReal_mul (densityCap R).coe_nonneg]
    change 1 ≤ ENNReal.ofReal (Real.exp (R+1/2) * Real.exp (Z z - 1/2))
    rw [← Real.exp_add,← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.one_le_exp_iff]
    linarith [(abs_le.mp bound).1]
  change (law W ν).restrict D ≤ (densityCap R : ℝ≥0∞) • ((law W ν).restrict S).map θ
  rw [eq]
  refine Measure.le_iff.mpr fun U hu => ?_
  rw [smul_apply,smul_eq_mul,withDensity_apply _ hu,
      ← lintegral_const_mul _ (tilt_meas.comp (cell_meas W ν B))]
  exact le_trans (le_of_eq (lintegral_one.trans (Measure.restrict_apply_univ U)).symm)
    (lintegral_mono_ae (ae_restrict_of_ae low))

variable [F.IsComplete P] [F.IsRightContinuous]
open Group17.StableArray (Sheet startQ stopQ)

theorem cell_future (B : NoiseSet) (t : ℝ≥0)
    (before : ∀ p ∈ B.carrier, p.1 ≤ (t:ℝ)) (z : Sample W ν) :
    futureWhite (Canon.driver W ν) t (T W ν (unitCell B) z) =
    futureWhite (Canon.driver W ν) t z := by
  funext i
  let A := (G23.JointLaw.cell i).rectangle (t + startQ i.val) (t + stopQ i.val)
  have hx : A.carrier ∩ B.carrier = ∅ := by
    refine eq_empty_of_forall_notMem fun p hp => ?_
    have ht : (t:ℝ) ≤ ((t + startQ i.val:ℝ≥0):ℝ) := by simp
    exact (ht.trans_lt hp.1.1.1).not_ge (before p hp.2)
  change Real.sqrt 2 * DotCM.translate (unitCell B) (input W ν z).1 A =
    Real.sqrt 2 * (input W ν z).1 A
  rw [DotCM.translate,cell_overlap,hx,measureReal_empty,zero_div,add_zero]

theorem physical_swap (B : NoiseSet) (hb : 0 < volume.real B.carrier)
    (t : ℝ≥0) (before : ∀ p ∈ B.carrier, p.1 ≤ (t:ℝ))
    {S : Set (Sample W ν)} (hs : MeasurableSet[Canon.history W ν t] S) {R : ℝ}
    (clip : ∀ᵐ z ∂law W ν, z ∈ S → |readCell W ν B z| ≤ R) :
    let θ := T W ν (unitCell B)
    let η := T W ν (-unitCell B)
    TestDensity (law W ν) S θ (densityCap R) ∧
      Swap (law W ν) (Canon.history W ν) t (futureWhite (Canon.driver W ν) t) S
        (η ⁻¹' S) θ η ∧ MapsTo θ S (η ⁻¹' S) := by
  intro θ η
  have m := (Canon.history W ν).le t S hs
  have d := restricted_density W ν B hb m clip
  have left : Function.LeftInverse η θ := T_inverse W ν _
  have right : Function.RightInverse η θ := by
    have inv := T_inverse W ν (-unitCell B)
    rw [neg_neg] at inv
    exact inv
  have mi : MeasurableSet[Canon.history W ν t] (η ⁻¹' S) := past_T W ν _ t hs
  have mt : Measurable θ := measurable_T W ν _
  refine ⟨d,⟨⟨hs,⟨mt.aemeasurable,densityCap R,dominate d mt⟩,
    fun _ hx => hs.inter (past_T W ν _ t hx),ae_of_all _ (cell_future W ν B t before)⟩,
    mi,mt,measurable_T W ν _,fun _ hx => mi.inter (past_T W ν _ t hx),
    ae_of_all _ left,ae_of_all _ right,densityCap R,inverse_cap W ν B hb m clip⟩,?_⟩
  intro z hz
  change η (θ z) ∈ S
  rwa [left z]

end SHEUnified.PairFive.Separate.Canonical

