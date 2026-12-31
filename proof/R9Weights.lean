import R6White
import R7Upper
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

omit [F.IsRightContinuous] in
theorem marked_weight (s : ℝ≥0) {V : Ω → ℝ} (hi : Integrable V P)
    (hv : Measurable[F s] V) :
    ∃ w : MarkedData → ℝ, Measurable[Gate.markPast N s] w ∧
      P[V | jumpInput N] =ᵐ[P] w ∘ fullArray N .all := by
  let : P.IsComplete := Filtration.IsComplete.isComplete_measure F
  have h : Measurable[jumpPast N s] (P[V | jumpInput N]) :=
    Strong.meas_mod_null (P:=P) (fun _ => jumpPast_null N s)
      stronglyMeasurable_condExp.measurable (jump_causal N s hi hv).symm
  have le : jumpPast N s ≤ evaluations N .all := by
    intro B hb
    obtain ⟨A,⟨E,hE,rfl⟩,he⟩ := Gate.past_bound N s B hb
    have m1 := ((Cells.measurable_oldMarks s).comp (Gate.joint_record_meas N)) hE
    obtain ⟨S,hS,e⟩ := (evaluations_set_iff N .all _).mp m1
    exact (evaluations_set_iff N .all _).mpr ⟨S,hS,he.trans e⟩
  obtain ⟨w,mw,e⟩ := fullArray_factor N (h.mono le le_rfl)
  have ho := Strong.meas_mod_null (P:=P) (fun _ => jumpPast_null N s) h e
  exact ⟨w,fun _ h => ⟨mw h,ho h⟩,e⟩

omit [F.IsRightContinuous] in
theorem white_weight (W : WhiteNoise P F) (s : ℝ≥0) {V : Ω → ℝ} (hi : Integrable V P)
    (hv : Measurable[F s] V) :
    ∃ w : WhiteData → ℝ, Measurable[arrayPast W s] w ∧
      P[V | whiteInput W] =ᵐ[P] w ∘ whiteRecord W := by
  let : P.IsComplete := Filtration.IsComplete.isComplete_measure F
  have h : Measurable[whitePast W s] (P[V | whiteInput W]) :=
    Strong.meas_mod_null (P:=P) (fun _ => whitePast_null W s)
      stronglyMeasurable_condExp.measurable (white_causal W s hi hv).symm
  have le : whitePast W s ≤ aug P (MeasurableSpace.comap (whiteCode W) inferInstance) :=
    fun S hS => whiteCode_complete W S (((whitePast_le W s).trans inf_le_right) S hS)
  obtain ⟨k,mk,ek⟩ := Cells.standard_factor (measurable_whiteCode W) (h.mono le le_rfl)
  obtain ⟨g,mg,eg⟩ := Strong.white_read W
  have e : P[V | whiteInput W] =ᵐ[P] (k ∘ g) ∘ whiteRecord W :=
    ek.trans (eg.mono fun _ h => congrArg k h)
  have ho := Strong.meas_mod_null (P:=P) (fun _ => whitePast_null W s) h e
  exact ⟨k ∘ g,fun _ h => ⟨(mk.comp mg) h,ho h⟩,e⟩

end DotCM.Fields
#check @DotCM.Fields.marked_weight
#print axioms DotCM.Fields.marked_weight
#check @DotCM.Fields.white_weight
#print axioms DotCM.Fields.white_weight
