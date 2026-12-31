import DS5Fixed
import DS5TrialRun

/-! The finite-scale edit acts on one original atom and stays in the
same window. No auxiliary point, normalized law or fake atom is used. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Unified.Local16.Strong
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.Grid
set_option maxHeartbeats 1400000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
universe u w
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {q H a K A h k b R c C U V : ℝ}
  {p n : Trial P F q H a K A h} {X : Paths.Process Ω} {θ η : Ω → Ω} {δ : Ω → State}
  {E : Type} [MeasurableSpace E] {N : Ω → E} {μ : State} {r : ℝ≥0}
  {S T : Set Ω} {L : ℝ≥0}
open SHEUnified.PairFive (labels finite_labels)
open Dot03Separation (Wp Wm)
open DS5.Detection
variable {β D α γ c₂ p₀ ξ M m₀ : ℝ} {hq : 2 < q} {hk : 0 < K}
  {z : Stage.{u,w} q H a β K A D hq hk}
  {Y : Paths.Process z.Ω} {T₀ : labels z.h → z.Ω → z.Ω}
open Unified.Couple Unified.Stable Unified.Local16 Unified.Theory07.Killing
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open G23.JointLaw (WhiteData MarkedData WhiteLaw MarkedLaw)
open Group17.StableArray (futureArray)
open DS5.Cut (InitialMean DeterministicGrowth white_use marked_use)
variable {r₀ : ℝ} {j : Stable.Index} {W : GaussianAt z} {D₀ : PoissonAt j z}


open DS5.First (Replaces first_at replace_id)
variable {C₀ : Set Ω} {D₁ : MarkedPRM j P F} {W₁ : Window j}
    {w₁ : Ω → ℝ} {B₀ : ℝ}

theorem first_support (edit : Replaces D₁ W₁ θ C₀ w₁)
    (cut : ∀ᵐ x ∂P.restrict S, x ∈ C₀)
    (size : ∀ y ∈ W₁.carrier, y.2.2 ≤ B₀) :
    ∀ᵐ x ∂P.restrict S, ∃ p p' : Point,
      p.2.2 ≤ B₀ ∧ p'.2.2 ≤ B₀ ∧ D₁.N (θ x) + Measure.dirac p =
        D₁.N x + Measure.dirac p' := by
  filter_upwards [cut,ae_restrict_of_ae edit,ae_restrict_of_ae (first_at D₁ W₁)]
    with x hc he hf
  obtain ⟨yes,_,new,eq⟩ := he.2 hc
  obtain ⟨old,_,_,mass⟩ := hf yes
  refine ⟨_,_,size _ old.1.1,size _ new,?_⟩
  rw [eq]
  exact replace_id mass _

theorem first_one {N : PoissonAt j z}
    (h : letI := z.m; letI := z.pr; ∀ e, ∃ (W : Window j) (C : Set z.Ω) (w : z.Ω → ℝ),
           Replaces N W (T₀ e) C w ∧ (∀ᵐ x ∂z.P.restrict (z.d true e).cut, x ∈ C) ∧
           ∀ y ∈ W.carrier, y.2.2 ≤ B₀ * z.h ^ (3/(2*j.val))) :
    OneMark z T₀ N B₀ := by
  letI := z.m
  letI := z.pr
  intro e
  obtain ⟨_,_,_,edit,cut,sz⟩ := h e
  exact first_support edit cut sz

#print axioms first_support
#print axioms first_one
end DS5.Grid
