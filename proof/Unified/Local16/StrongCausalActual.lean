import Unified.Local16.StrongOriginalActual
import Unified.CouplePast

/- Adaptedness of the selected process to the completed noise past.
The full weak equation is preserved on every original realization. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal ProbabilityTheory
namespace Unified.Local16.Strong
open Couple
open G23.JointLaw (WhiteData MarkedData WhiteLaw MarkedLaw whiteRecord)
open Group17.StableArray (fullArray)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {μ : State} {γ : ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {δ : Stable.Index} {t : ℝ≥0}

theorem white_adapted {W : WhiteNoise P F} {b : Fixed 2}
    (x : WhitePath W b.scheme γ μ X u) (t : ℝ≥0) :
    Measurable[whitePast W t] (X t) := by
  have h : RootAux.Admissible 2 γ := ⟨by norm_num,le_rfl,x.range.1,x.range.2⟩
  obtain ⟨S,hc,V,Y,v,y⟩ := white_source b h μ
  obtain ⟨k,hk⟩ := white_core (b:=b) hc y
  have hr := white_reference (b:=b) hc x y hk
  refine adapted_to_past (m:=m) (P:=P) (F:=F) (X:=X) (t:=t)
    (U:=whiteInput W) (V:=whitePast W t) (whiteInput_le W) (fun _ => whitePast_null W t)
    (fun _ => white_causal W t) (x.data.adapted t) ?_
  have hm : Measurable[whiteInput W] (whiteCode W) := Measurable.of_comap_le (whiteCode_le W)
  exact meas_mod_null (m:=m) (P:=P) (U:=whiteInput W) (fun _ => whiteInput_null W)
    ((measurable_pi_apply t).comp (hr.measurable.comp hm))
    (hr.agrees.mono fun _ hw => congrFun hw.symm t)

theorem marked_adapted {D : Stable.MarkedPRM δ P F} {b : Fixed δ.val}
    (x : MarkedPath D b.scheme γ μ X u) (t : ℝ≥0) :
    Measurable[jumpPast D t] (X t) := by
  have h : RootAux.Admissible δ.val γ := ⟨δ.property.1,δ.property.2.le,x.range.1,x.range.2⟩
  obtain ⟨S,hc,J,Y,v,y⟩ := marked_source δ b h μ
  obtain ⟨k,hk⟩ := marked_core (b:=b) hc y
  have hr := marked_reference (b:=b) hc x y hk
  refine adapted_to_past (m:=m) (P:=P) (F:=F) (X:=X) (t:=t)
    (U:=jumpInput D) (V:=jumpPast D t) (jumpInput_le D) (fun _ => jumpPast_null D t)
    (fun _ => jump_causal D t) (x.data.adapted t) ?_
  have hm : Measurable[jumpInput D] (jumpCode D) := Measurable.of_comap_le (jumpCode_le D)
  exact meas_mod_null (m:=m) (P:=P) (U:=jumpInput D)
    (fun S hS => ((jumpPast_le D 0).trans inf_le_right) S (jumpPast_null D 0 hS))
    ((measurable_pi_apply t).comp (hr.measurable.comp hm))
    (hr.agrees.mono fun _ hw => congrFun hw.symm t)

theorem white_reader_adapted {W : WhiteNoise P F} {b : Fixed 2}
    (x : WhitePath W b.scheme γ μ X u) {ρ : Measure WhiteData} {K : Laws WhiteData}
    [IsMarkovKernel K] {f : Reader WhiteData}
    (hf : RepresentsFamily (WhiteLaw.{0} b.regular γ) ρ K f) (t : ℝ≥0) :
    Measurable[whitePast W t] (fun w => (f (μ,whiteRecord W w)).val t) :=
  meas_mod_null (m:=m) (P:=P) (U:=whitePast W t) (fun _ => whitePast_null W t) (white_adapted (b:=b) x t)
    ((white_original (b:=b) x hf).2.mono fun _ hw => (hw t).symm)

theorem marked_reader_adapted {D : Stable.MarkedPRM δ P F} {b : Fixed δ.val}
    (x : MarkedPath D b.scheme γ μ X u) {ρ : Measure MarkedData} {K : Laws MarkedData}
    [IsMarkovKernel K] {f : Reader MarkedData}
    (hf : RepresentsFamily (MarkedLaw.{0} (α:=δ) b.regular γ) ρ K f) (t : ℝ≥0) :
    Measurable[jumpPast D t] (fun w => (f (μ,fullArray D .all w)).val t) :=
  meas_mod_null (m:=m) (P:=P) (U:=jumpPast D t) (fun _ => jumpPast_null D t) (marked_adapted (b:=b) x t)
    ((marked_original_map (b:=b) x hf).2.mono fun _ hw => (hw t).symm)

end Unified.Local16.Strong
