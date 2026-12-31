import Unified.Local16.StrongFinalActual

/- Universal realization and deterministic array restart on the very same
realization of the original weak equation. The universe of the original
sample space is arbitrary. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal ProbabilityTheory
namespace Unified.Local16.Strong
open G23.JointLaw (law path path_meas path_agrees WhiteLaw MarkedLaw WhiteData MarkedData
  Joint whiteRecord white_meas)
open Group17.StableArray (fullArray fullArray_meas_filtered futureArray)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc cad_standard

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {a γ : ℝ} {μ : State} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {δ : Stable.Index}

theorem white_swapped {W : WhiteNoise P F} {b : Fixed 2} (x : WhitePath W b.scheme γ μ X u) :
    Swapped (WhiteLaw.{0} b.regular γ) μ
      (P.map fun w => (whiteRecord W w,path μ X w)) := by
  have h : RootAux.Admissible 2 γ := ⟨by norm_num,le_rfl,x.range.1,x.range.2⟩
  obtain ⟨S,hc,V,Y,v,y⟩ := white_source b h μ
  exact swap_sample x.data (white_meas W)
    ⟨h,S,V,Y,v,⟨y.data,y.equation⟩,white_joint (b:=b) hc x y⟩

theorem marked_swapped {D : Stable.MarkedPRM δ P F} {b : Fixed δ.val}
    (x : MarkedPath D b.scheme γ μ X u) :
    Swapped (MarkedLaw.{0} (α:=δ) b.regular γ) μ
      (P.map fun w => (fullArray D .all w,path μ X w)) := by
  have h : RootAux.Admissible δ.val γ :=
    ⟨δ.property.1,δ.property.2.le,x.range.1,x.range.2⟩
  obtain ⟨S,hc,J,Y,v,y⟩ := marked_source δ b h μ
  exact swap_sample x.data (fullArray_meas_filtered D .all)
    ⟨h,S,J,Y,v,⟨y.data,y.equation⟩,marked_joint (b:=b) hc x y⟩

theorem white_original {W : WhiteNoise P F} {b : Fixed 2}
    (x : WhitePath W b.scheme γ μ X u)
    {ρ : Measure WhiteData} {K : Laws WhiteData} [IsMarkovKernel K] {f : Reader WhiteData}
    (hf : RepresentsFamily (WhiteLaw.{0} b.regular γ) ρ K f) :
    MeasurePreserving (whiteRecord W) P ρ ∧
    ∀ᵐ w ∂P, ∀ t, (f (μ,whiteRecord W w)).val t = X t w :=
  original_law hf x.data (white_meas W) (white_swapped (b:=b) x)

theorem marked_original_map {D : Stable.MarkedPRM δ P F} {b : Fixed δ.val}
    (x : MarkedPath D b.scheme γ μ X u)
    {ρ : Measure MarkedData} {K : Laws MarkedData} [IsMarkovKernel K] {f : Reader MarkedData}
    (hf : RepresentsFamily (MarkedLaw.{0} (α:=δ) b.regular γ) ρ K f) :
    MeasurePreserving (fullArray D .all) P ρ ∧
    ∀ᵐ w ∂P, ∀ t, (f (μ,fullArray D .all w)).val t = X t w :=
  original_law hf x.data (fullArray_meas_filtered D .all) (marked_swapped (b:=b) x)

theorem white_restart_array {W : WhiteNoise P F} {b : Fixed 2}
    (x : WhitePath W b.scheme γ μ X u)
    {ρ : Measure WhiteData} [IsProbabilityMeasure ρ] {K : Laws WhiteData}
    [IsMarkovKernel K] {f : Reader WhiteData}
    (hf : RepresentsFamily (WhiteLaw.{0} b.regular γ) ρ K f)
    (r : ℝ≥0) (hc : WeakAfter P (path μ X) (futureWhite W r) r
      (Swapped (WhiteLaw.{0} b.regular γ))) :
    ∃ g : WhiteData → WhiteData, Measurable g ∧
      futureWhite W r =ᵐ[P] g ∘ whiteRecord W ∧
      ∀ᵐ a ∂ρ, tail r (f (μ,a)) = f ((f (μ,a)).val r,g a) := by
  obtain ⟨hm,g,hg,he⟩ := white_future W r
  have hp := (white_original (b:=b) x hf).1
  exact ⟨g,hg,he,restart_input hf.measurable hf.carries r hp.measurable.aemeasurable hp.map_eq
    (path_meas x.data) (hf.unique _ _ (white_swapped (b:=b) x))
    hm.aemeasurable hg he hf.unique hc⟩

theorem marked_restart_array {D : Stable.MarkedPRM δ P F} {b : Fixed δ.val}
    (x : MarkedPath D b.scheme γ μ X u)
    {ρ : Measure MarkedData} [IsProbabilityMeasure ρ] {K : Laws MarkedData}
    [IsMarkovKernel K] {f : Reader MarkedData}
    (hf : RepresentsFamily (MarkedLaw.{0} (α:=δ) b.regular γ) ρ K f)
    (r : ℝ≥0) (hc : WeakAfter P (path μ X) (futureArray D r) r
      (Swapped (MarkedLaw.{0} (α:=δ) b.regular γ))) :
    ∃ g : MarkedData → MarkedData, Measurable g ∧
      futureArray D r =ᵐ[P] g ∘ fullArray D .all ∧
      ∀ᵐ a ∂ρ, tail r (f (μ,a)) = f ((f (μ,a)).val r,g a) := by
  obtain ⟨hm,g,hg,he⟩ := marked_future D r
  have hp := (marked_original_map (b:=b) x hf).1
  exact ⟨g,hg,he,restart_input hf.measurable hf.carries r hp.measurable.aemeasurable hp.map_eq
    (path_meas x.data) (hf.unique _ _ (marked_swapped (b:=b) x))
    hm.aemeasurable hg he hf.unique hc⟩

end Unified.Local16.Strong
