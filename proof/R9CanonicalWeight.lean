import R9Weights
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Unified
open scoped NNReal ENNReal BoundedContinuousFunction
open SHEClosed.Actual SHEClosed.Actual.Tight Unified.Local16 Unified.Local17
namespace DotCM.Fields
open DotCM.Mix Unified.Conv
open scoped Unified.Conv InnerProductSpace RealInnerProductSpace
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {γ : ℝ} {X Y Z : Paths.Process Ω} {u v : Paths.Field Ω}

open G23.JointLaw (MarkedData MarkedLaw)
open Unified.Stable Group17.StableArray
open SHEUnified.Group22.PathReader (leftDensity)
attribute [local instance] Strong.cad_standard
variable {α : Stable.Index} [IsProbabilityMeasure P] (N : MarkedPRM α P F)
    [F.IsComplete P] [F.IsRightContinuous]
    {b : Strong.Fixed α.val} {ρ : Measure MarkedData} {K : Strong.Laws MarkedData}
    [IsMarkovKernel K] {r : Strong.Reader MarkedData} {s h : ℝ≥0} {x c : ℝ} {w : MarkedData → ℝ}
    {L : Set MarkedData} {T : MarkedData → MarkedData} {μ : Strong.State} {hh : 0 < h} {hc : 1 < c}
open DS5.Config (Sample probLaw driver)

open Unified.Couple
open G23.JointLaw (WhiteData whiteRecord)
open scoped ProbabilityTheory

open Unified.Shift

omit [IsProbabilityMeasure P] in
theorem event_mod {U : MeasurableSpace Ω} {A B : Set Ω} 
    (nul : ∀ S, P S = 0 → MeasurableSet[U] S)
    (e : A =ᵐ[P] B) (h : MeasurableSet[U] B) : MeasurableSet[U] A := by
  rw [← symmDiff_symmDiff_cancel_left B A]
  exact h.symmDiff (nul _ (measure_symmDiff_eq_zero_iff.mpr e.symm))

theorem marked_canonical_input (α : Stable.Index) :
    (inferInstance : MeasurableSpace (Sample α)) ≤ jumpInput (driver α) := by
  let D := driver α
  have mh : Measurable[jumpInput D] D.N := by
    intro A hA
    obtain ⟨B,hB,H⟩ := Shift.prm_event (probLaw α) α hA
    have e := H (DS5.Config.F α) D
    have hm : Measurable[jumpInput D] (Shift.profile D.count id) :=
      by
        have values := jumpInput_count D
        let : MeasurableSpace (Sample α) := jumpInput D
        exact measurable_pi_iff.mpr values
    change MeasurableSet[jumpInput D] (D.N ⁻¹' A)
    rw [← symmDiff_symmDiff_cancel_left (Shift.profile D.count id ⁻¹' B) (D.N ⁻¹' A)]
    exact (hm hB).symmDiff (((jumpPast_le D 0).trans inf_le_right) _
      (jumpPast_null D 0 (measure_symmDiff_eq_zero_iff.mpr e.symm)))
  intro S hS
  obtain ⟨B,hB,e⟩ := hS
  exact event_mod (P:=probLaw α) (B:=D.N ⁻¹' B)
    (fun A h => ((jumpPast_le D 0).trans inf_le_right) A (jumpPast_null D 0 h)) e (mh hB)

theorem marked_array_weight (α : Stable.Index) (s : ℝ≥0) {V : Sample α → ℝ}
    (hi : Integrable V (probLaw α)) (hv : Measurable[DS5.Config.F α s] V) :
    ∃ w : MarkedData → ℝ, Measurable[Gate.markPast (driver α) s] w ∧
      V =ᵐ[probLaw α] w ∘ fullArray (driver α) .all := by
  have hm := (hv.mono ((DS5.Config.F α).le s) le_rfl).mono (marked_canonical_input α) le_rfl
  obtain ⟨w,mw,e⟩ := marked_weight (driver α) s hi hv
  rw [condExp_of_stronglyMeasurable (jumpInput_le _) hm.stronglyMeasurable hi] at e
  exact ⟨w,mw,e⟩

theorem white_canonical_input (W : WhiteNoise P F) (ν : Measure Unit) [IsProbabilityMeasure ν] :
    (inferInstance : MeasurableSpace (Canon.Sample W ν)) ≤ whiteInput (Canon.driver W ν) := by
  let D := Canon.driver W ν
  have hm : Measurable[whiteInput D] (fun z : Canon.Sample W ν => fun A => D.value A z) :=
    by
      have values := whiteInput_value D
      let : MeasurableSpace (Canon.Sample W ν) := whiteInput D
      exact Measurable.of_eval values
  have mh : Measurable[whiteInput D] (Canon.input W ν) := by
    convert hm.prodMk (measurable_const (a:=())) using 1
    funext z
    exact Prod.ext rfl (Subsingleton.elim _ _)
  intro S hS
  obtain ⟨B,hB,e⟩ := hS
  exact event_mod (P:=Canon.law W ν) (B:=Canon.input W ν ⁻¹' B)
    (fun _ => whiteInput_null D) e (mh hB)

theorem white_array_weight (W : WhiteNoise P F) (ν : Measure Unit) [IsProbabilityMeasure ν]
    (s : ℝ≥0) {V : Canon.Sample W ν → ℝ}
    (hi : Integrable V (Canon.law W ν)) (hv : Measurable[Canon.history W ν s] V) :
    ∃ w : WhiteData → ℝ, Measurable[arrayPast (Canon.driver W ν) s] w ∧
      V =ᵐ[Canon.law W ν] w ∘ whiteRecord (Canon.driver W ν) := by
  have hm := (hv.mono ((Canon.history W ν).le s) le_rfl).mono (white_canonical_input W ν) le_rfl
  obtain ⟨w,mw,e⟩ := white_weight (Canon.driver W ν) s hi hv
  rw [condExp_of_stronglyMeasurable (whiteInput_le _) hm.stronglyMeasurable hi] at e
  exact ⟨w,mw,e⟩

end DotCM.Fields
#check @DotCM.Fields.event_mod
#print axioms DotCM.Fields.event_mod
#check @DotCM.Fields.marked_canonical_input
#print axioms DotCM.Fields.marked_canonical_input
#check @DotCM.Fields.marked_array_weight
#print axioms DotCM.Fields.marked_array_weight
#check @DotCM.Fields.white_canonical_input
#print axioms DotCM.Fields.white_canonical_input
#check @DotCM.Fields.white_array_weight
#print axioms DotCM.Fields.white_array_weight
