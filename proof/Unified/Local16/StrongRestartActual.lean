import Unified.Local16.StrongDiffuseActual

/- The canonical input shift depends on the cut and the fixed reference
driver only. Every start uses the same reader and the same input shift. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace Unified.Local16.Strong
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
local instance RestartActual_nonempty : Nonempty Cad := ⟨⟨fun _ => 0,IsCadlag.const⟩⟩

open ClockRoot SheTheorem
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open SHEClosed.Actual (amplitude amplitude_pred)
open G23.JointLaw (WhiteData MarkedData WhiteLaw MarkedLaw whiteRecord white_meas
  path path_meas path_agrees)
open Group17.StableArray (fullArray fullArray_meas_filtered futureArray Sheet Address
  boxValue startQ stopQ asWindow exists_box)
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {δ : Stable.Index} {a γ : ℝ} {μ : State} {u : Paths.Field Ω}
    {X : Paths.Process Ω} {d : Driver P F a} {ξ : Ω → State} {Z : Ω → Cad}

universe w

theorem white_restart_all {W : WhiteNoise P F} {b : Fixed 2}
    (x : WhitePath W b.scheme γ μ X u)
    {ρ : Measure WhiteData} {K : Laws WhiteData} [IsMarkovKernel K] {f : Reader WhiteData}
    (hf : RepresentsFamily (WhiteLaw.{0} b.regular γ) ρ K f) (r : ℝ≥0) :
    ∀ᵐ z ∂P, ∀ t, X (r+t) z = (f (X r z,futureWhite W r z)).val t :=
  white_restart (b:=b) x hf r (white_weak_after (b:=b) x hf r)

theorem marked_restart_all {D : Stable.MarkedPRM δ P F} {b : Fixed δ.val}
    (x : MarkedPath D b.scheme γ μ X u)
    {ρ : Measure MarkedData} {K : Laws MarkedData} [IsMarkovKernel K] {f : Reader MarkedData}
    (hf : RepresentsFamily (MarkedLaw.{0} (α:=δ) b.regular γ) ρ K f) (r : ℝ≥0) :
    ∀ᵐ z ∂P, ∀ t, X (r+t) z = (f (X r z,futureArray D r z)).val t :=
  marked_restart (b:=b) x hf r (marked_weak_after (b:=b) x hf r)

def WhiteRestart (ρ : Measure WhiteData) (f : Reader WhiteData) : Prop :=
  ∀ r : ℝ≥0, ∃ g : WhiteData → WhiteData, Measurable g ∧
    (∀ {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] (W : WhiteNoise P F),
      futureWhite W r =ᵐ[P] g ∘ whiteRecord W) ∧
    ∀ μ : State, ∀ᵐ a ∂ρ, tail r (f (μ,a)) = f ((f (μ,a)).val r,g a)

def MarkedRestart (δ : Stable.Index) (ρ : Measure MarkedData) (f : Reader MarkedData) : Prop :=
  ∀ r : ℝ≥0, ∃ g : MarkedData → MarkedData, Measurable g ∧
    (∀ {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] (D : Stable.MarkedPRM δ P F),
      futureArray D r =ᵐ[P] g ∘ fullArray D .all) ∧
    ∀ μ : State, ∀ᵐ a ∂ρ, tail r (f (μ,a)) = f ((f (μ,a)).val r,g a)

theorem white_family_restart {b : Fixed 2} (h : RootAux.Admissible 2 γ)
    {ρ : Measure WhiteData} [IsProbabilityMeasure ρ]
    {K : Laws WhiteData} [IsMarkovKernel K] {f : Reader WhiteData}
    (hf : RepresentsFamily (WhiteLaw.{0} b.regular γ) ρ K f) : WhiteRestart.{w} ρ f := by
  intro r
  obtain ⟨S,hc,V,Y,v,y⟩ := white_source b h 0
  obtain ⟨_,g,hg,he⟩ := white_future V r
  refine ⟨g,hg,?_,?_⟩
  · intro Δ m Q hp G cg rg W
    exact white_shift_transfer W V hc r hg he
  intro μ
  obtain ⟨U,_,W,Z,z,x⟩ := white_source b h μ
  have hc' := white_cut (b:=b) x hf r hg (white_shift_transfer W V hc r hg he)
  exact restart_canonical hf.measurable hf.carries r hg hf.unique
    (hc'.mp (white_weak_after (b:=b) x hf r))

theorem marked_family_restart {b : Fixed δ.val} (h : RootAux.Admissible δ.val γ)
    {ρ : Measure MarkedData} [IsProbabilityMeasure ρ]
    {K : Laws MarkedData} [IsMarkovKernel K] {f : Reader MarkedData}
    (hf : RepresentsFamily (MarkedLaw.{0} (α:=δ) b.regular γ) ρ K f) :
    MarkedRestart.{w} δ ρ f := by
  intro r
  obtain ⟨S,hc,V,Y,v,y⟩ := marked_source δ b h 0
  obtain ⟨_,g,hg,he⟩ := marked_future V r
  refine ⟨g,hg,?_,?_⟩
  · intro Δ m Q hp G cg rg D
    exact marked_shift_transfer D V hc r hg he
  intro μ
  obtain ⟨U,_,D,Z,z,x⟩ := marked_source δ b h μ
  have hc' := marked_cut (b:=b) x hf r hg (marked_shift_transfer D V hc r hg he)
  exact restart_canonical hf.measurable hf.carries r hg hf.unique
    (hc'.mp (marked_weak_after (b:=b) x hf r))

end Unified.Local16.Strong

#check @Unified.Local16.Strong.white_restart_all
#print axioms Unified.Local16.Strong.white_restart_all
#check @Unified.Local16.Strong.marked_restart_all
#print axioms Unified.Local16.Strong.marked_restart_all
#check @Unified.Local16.Strong.white_family_restart
#print axioms Unified.Local16.Strong.white_family_restart
#check @Unified.Local16.Strong.marked_family_restart
#print axioms Unified.Local16.Strong.marked_family_restart
