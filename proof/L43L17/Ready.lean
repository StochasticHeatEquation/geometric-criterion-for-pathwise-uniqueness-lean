import L43L17.Start
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified
open Unified.Stable SheTheorem Group06.Disjoint
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.RealRows.Same43
universe u
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a q H K C c h : ℝ} {α : Index}
    {s v : ℝ≥0} {I : ℝ≥0 → Ω → ℝ}

open Unified.Theory07.Killing Unified.Theory10 Unified.Theory10.Window
open Unified.Theory11 Unified.Theory11.Restart43
open Unified.DotTakeover.L44
open SHEUnified.R2
open RegularizedBounds (mass)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {j : ℕ} {p : Origin Ω K q j}
    {X Y : ℝ≥0 → Ω → FiniteMeasure ℝ} {u b d : ℝ≥0 → Ω → ℝ → ℝ}
    {steps : List Stage} {E : SegmentLaw Ω} {B : GlobalLaw Ω} {R : Noise45 Ω}
    [F.IsComplete P]


open Unified.DotTakeover Unified.Theory11.BandClosure FiniteTable
open Unified.Theory11.White43
open OrderChain OrderChain.StabilityB OrderChain.Terminal OrderChain.Projection
open Unified.LinearInputs16 Unified.LinearInputs16.Unique Unified.Group16Stop
variable [F.IsRightContinuous] {L : ℝ} {U : Set ℝ}


/-- No extra driving noise or path. The selected measure, free path,
dominating martingale and local tests come from this one evolution. -/
structure Ready (p : Origin Ω K q j) (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (R : Noise45 Ω) (steps : List Stage) (d u b : ℝ≥0 → Ω → ℝ → ℝ)
    (X Y : ℝ≥0 → Ω → FiniteMeasure ℝ) (J : ℝ≥0 → Ω → ℝ) : Prop where
  law : Signed43.MassLaw P (after F p.t) R (sealed p) steps (2-p.t) d u (initial p) X
  above : Domination45 P (after F p.t) R (2-p.t) d b p.δ X Y J
  entry : mass Y 0 =ᵐ[P] fun z => ((p.δ z).mass : ℝ)

def actual_stopped {J : ℝ≥0 → Ω → ℝ}
    (g : Scheduled (after F p.t) P (sealed p) steps (2-p.t) E B u b (initial p) X Y)
    (h : Ready p P F R steps d u b X Y J)
    (hd : Measurable[F p.t] p.δ)
    {A : ℝ} (hδ : ∀ᵐ z ∂P, ((p.δ z).mass : ℝ) ≤ A * (Unified.Theory07.Killing.s j)^a)
    (w : Ω → ℝ) (wm : Measurable[F (p.t - (Unified.Theory07.Killing.s j).toNNReal)] w)
    (wb : ∀ᵐ z ∂P, 0 ≤ w z ∧ w z ≤ (Unified.Theory07.Killing.s j)^a)
    (cut : Set Ω) (mc : MeasurableSet[F p.t] cut) :
    Stopped P F (roll p X) H a A :=
  stopped g h.law h.above h.entry hd (exit_integrable hd hδ) hδ w wm wb cut mc

end DS5.RealRows.Same43
