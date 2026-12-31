import Unified.L15Boundary.LabelBuilder
import CMImageBranch
import CMCanon
import DS5Edited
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

/-- A causal edit strictly to the right of v leaves every raw measurable
event fixed. The assertion also includes the independent initial input. -/
theorem raw_before (B : NoiseSet) {v : ℝ≥0}
    (later : ∀ z ∈ B.carrier, (v:ℝ) < z.1) :
    raw W ν v ≤ DS5.Edited.agree (law W ν) univ (T W ν (unitCell B)) id := by
  refine sup_le ?_ (iSup_le fun A => ?_)
  · rintro _ ⟨S,_,rfl⟩
    exact ae_of_all _ (fun _ _ => Iff.rfl)
  · have dis : A.val.carrier ∩ B.carrier = ∅ := by
      ext z
      exact ⟨fun h => ((later z h.2).not_ge (A.property z h.1)).elim,fun h => h.elim⟩
    have fixed (x : Sample W ν) :
        noise W ν A.val (T W ν (unitCell B) x) = noise W ν A.val x := by
      change DotCM.translate (unitCell B) (input W ν x).1 A.val = (input W ν x).1 A.val
      rw [DotCM.translate,cell_overlap,dis]
      simp
    rintro _ ⟨S,_,rfl⟩
    refine ae_of_all _ fun x _ => ?_
    change noise W ν A.val (T W ν (unitCell B) x) ∈ S ↔ noise W ν A.val x ∈ S
    rw [fixed x]

theorem usual_before (B : NoiseSet) {s v : ℝ≥0} (lt : s < v)
    (later : ∀ z ∈ B.carrier, (v:ℝ) < z.1) :
    Canon.history W ν s ≤ DS5.Edited.agree (law W ν) univ (T W ν (unitCell B)) id := by
  intro S hs
  unfold Canon.history usual at hs
  rw [Filtration.rightCont_eq] at hs
  have h : MeasurableSet[aug (law W ν) (raw W ν v)] S :=
    MeasurableSpace.measurableSet_iInf.mp (MeasurableSpace.measurableSet_iInf.mp hs v) lt
  obtain ⟨A,ma,he⟩ := h
  have eq : ∀ᵐ x ∂law W ν, x ∈ univ →
      (T W ν (unitCell B) x ∈ A ↔ x ∈ A) := raw_before W ν B later A ma
  change ∀ᵐ x ∂law W ν, x ∈ univ → (T W ν (unitCell B) x ∈ S ↔ x ∈ S)
  filter_upwards [eq,he,(qmp_T W ν (unitCell B)).ae he] with x hx ho ht
  intro hu
  specialize hx hu
  rw [ho,ht]
  exact hx

/-- Uniform weight preservation on the whole canonical input. The physical
box begins at s+h/4, so the right-continuous history at s still suffices. -/
theorem physical_past (s : ℝ≥0) {h : ℝ≥0} (hh : 0 < h) (x : ℝ)
    {w : Sample W ν → ℝ} (mw : Measurable[Canon.history W ν s] w) :
    ∀ᵐ z ∂law W ν, w (T W ν (unitCell (physical s h x)) z) = w z := by
  let v : ℝ≥0 := s+h/8
  have lt : s < v := by unfold v; exact lt_add_of_pos_right _ (by positivity)
  have later : ∀ z ∈ (physical s h x).carrier, (v:ℝ) < z.1 := by
    intro z hz
    have hp : (0:ℝ) < h := hh
    change ((s+h/8:ℝ≥0):ℝ) < z.1
    push_cast
    exact lt_of_lt_of_le (by linarith) hz.1.1
  have e := usual_before W ν _ lt later
  let θ := T W ν (unitCell (physical s h x))
  have one (r : ℚ) : ∀ᵐ z ∂law W ν, z ∈ univ → (w (θ z) < (r:ℝ) ↔ w z < (r:ℝ)) :=
    e _ (mw (measurableSet_Iio (a:=(r:ℝ))))
  filter_upwards [ae_all_iff.mpr one] with z hz
  change w (θ z) = w z
  apply le_antisymm
  · by_contra! h
    obtain ⟨r,hr,hr'⟩ := exists_rat_btwn h
    exact hr'.not_ge ((hz r (mem_univ _)).mpr hr).le
  · by_contra! h
    obtain ⟨r,hr,hr'⟩ := exists_rat_btwn h
    exact hr'.not_ge ((hz r (mem_univ _)).mp hr).le

end SHEUnified.PairFive.Separate.Canonical

