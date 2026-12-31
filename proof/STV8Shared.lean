import STV8Translate

/-! Equality of the bivariate reader laws, for any representatives.
All deterministic starts are handled on the same reference input.
The null event in the pathwise equalities can depend on the starts. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open Unified.Theory07.Killing Unified.Local16.Strong Unified SheTheorem Unified.Local16
open SHEClosed.Joint (scaling)
open G23.JointLaw (WhiteData MarkedData WhiteLaw MarkedLaw whiteRecord)
open Group17.StableArray (fullArray)
open SHEUnified.Group22.PathReader (leftDensity)
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.Success.V8
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc
set_option maxHeartbeats 1000000
universe v w z
open Local17.Physical (focus powerIndex)
open Dot03Bridge.ScaleScheme (pre pre_interval pre_bounded zoom)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open Local17.Zoom (changed noise field)
open Local17.Zoom.Jump (scaledPRM)
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {E : Type} [MeasurableSpace E] {L L' : Measure E}
    {f g : Reader E} {α γ ξ x : ℝ} {U : Set ℝ}

theorem white_translates {L L' : Measure WhiteData} {f g : Reader WhiteData}
    (ha : RootAux.Admissible 2 γ) (hf : whiteMaps γ ξ U L f)
    (hg : whiteMaps γ ξ (centerWindow x U) L' g) : Translates x L f L' g := by
  obtain ⟨rfl,hξ,k,hk,hf⟩ := hf
  obtain ⟨_,_,k',hk',hg⟩ := hg
  let b : Fixed 2 :=
    ⟨ξ,hξ,univ,ordConnected_univ,fun h => (lt_irrefl _ h).elim,fun _ => rfl⟩
  obtain ⟨S,_,W,_,_,hX⟩ := white_source b ha 0
  have hn := (white_original (b:=b) hX hf).1
  have hm := (white_original (b:=centerFixed b x) (white_center_path (b:=b) hX x) hg).1
  apply translates_of_noise hn hm hf.measurable hg.measurable
  intro μ
  exact (white_original (b:=centerFixed b x)
    (white_center_path (b:=b) (realize_white W μ (b:=b) ha hf) x) hg).2

theorem marked_translates {L L' : Measure MarkedData} {f g : Reader MarkedData}
    (a : Stable.Index) (ha : RootAux.Admissible a.val γ) (hf : markMaps a γ ξ U L f)
    (hg : markMaps a γ ξ (centerWindow x U) L' g) : Translates x L f L' g := by
  obtain ⟨hξ,hU,hb,k,hk,hf⟩ := hf
  obtain ⟨_,_,_,k',hk',hg⟩ := hg
  let b : Fixed a.val :=
    ⟨ξ,hξ,U,hU,fun _ => hb,fun h => (a.property.2.ne h).elim⟩
  obtain ⟨S,_,D,_,_,hX⟩ := marked_source a b ha 0
  have hn := (marked_original_map (b:=b) hX hf).1
  have hm := (marked_original_map (b:=centerFixed b x) (marked_center_path (b:=b) hX x) hg).1
  apply translates_of_noise hn hm hf.measurable hg.measurable
  intro μ
  exact (marked_original_map (b:=centerFixed b x)
    (marked_center_path (b:=b) (realize_marked D μ (b:=b) ha hf) x) hg).2

/-- Push through the distribution of the two starts first, so there is
no need for an exceptional set uniform over uncountably many starts. -/
theorem Translates.disintegrate [IsProbabilityMeasure L] [IsProbabilityMeasure L']
    (h : Translates x L f L' g) (hf : Measurable f) (hg : Measurable g)
    (P : Measure Ω) {μ ν : Ω → State} (hμ : Measurable μ) (hν : Measurable ν) :
    ((((P.map (fun w => (μ w,ν w))).prod L).map (readBoth f))).map (centerPair x) =
      ((P.map (fun w => (centerState x (μ w),centerState x (ν w)))).prod L').map (readBoth g) := by
  ext T ht
  have hx := (center_cont x).measurable
  rw [Measure.map_apply (centerPair_meas x) ht,
    Measure.map_apply (readBoth_meas hf) (centerPair_meas x ht),
    Measure.map_apply (readBoth_meas hg) ht,
    readBoth_integral hf hμ hν (centerPair_meas x ht),
    readBoth_integral (X:=fun w => centerState x (μ w)) (Y:=fun w => centerState x (ν w)) hg (hx.comp hμ) (hx.comp hν) ht]
  refine lintegral_congr fun w => ?_
  rw [← h,Measure.map_apply (centerPair_meas x) ht]

omit [IsProbabilityMeasure P] in
/-- The joint restricted-law identity is stable under spatial centering. -/
theorem JointOnStart.center [IsProbabilityMeasure L] [IsProbabilityMeasure L']
    {Z : Ω → Pair} {A : Set Ω} {μ ν : Ω → State}
    (hl : JointOnStart P F Z A L f μ ν) (hz : Measurable Z)
    (hm : Measurable μ) (hn : Measurable ν)
    (h : Translates x L f L' g) (hf : Measurable f) (hg : Measurable g) :
    JointOnStart P F (centerPair x ∘ Z) A L' g (centerState x ∘ μ) (centerState x ∘ ν) := by
  intro B hB sub
  rw [← Measure.map_map (centerPair_meas x) hz,hl B hB sub]
  exact h.disintegrate hf hg _ hm hn

end DS5.Success.V8
#print axioms DS5.Success.V8.white_translates
#print axioms DS5.Success.V8.marked_translates
#print axioms DS5.Success.V8.Translates.disintegrate
#print axioms DS5.Success.V8.JointOnStart.center
