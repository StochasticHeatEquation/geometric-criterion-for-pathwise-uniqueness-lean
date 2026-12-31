import TriHeatPaired

open MeasureTheory Set Filter SheTheorem Unified Unified.Local16
open SHEClosed.Actual.Tight
open SHEUnified.Group19.Triangle.Slab
open Group02.RegDensity ClockRoot
open scoped NNReal ENNReal Topology Unified.Conv
noncomputable section
namespace SHEUnified.TriHeat
set_option maxHeartbeats 1000000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {a γ : ℝ} {T k : ℕ} {μ ν : FiniteMeasure ℝ} {u v : Paths.Field Ω}
    {Z : Paths.Process Ω} {d b : ClockRoot.Driver P F a}
    {N : ℝ≥0 → Ω → Conv.Space} {h : RootAux.Admissible a γ}

open SHEClosed.Actual SHEClosed.Actual.PathSpace SHEClosed.Actual.Limit
open SHEUnified.Group19.Triangle
open ProbabilityTheory TopologicalSpace
variable {V : ℕ → Paths.Field Ω} {Q : Measure (Ω × Space)} [IsProbabilityMeasure Q]

open Unified.Stable SHEUnified.Group19
open scoped Range

variable {φ : ℕ → ℕ}
variable {Ξ : Type*} [MetricSpace Ξ] [MeasurableSpace Ξ]
    [PolishSpace Ξ] [BorelSpace Ξ]
    {X : Ω → Ξ} {Y : Sample Q → Ξ}

variable {A₁ A₂ : Ω → ArrayR}

theorem FullLaw.observation (l : FullLaw P u V φ Q X Y)
    (j : Joint P u V A₁ A₂ Q φ) (s : SchemePath d .power γ μ Z u) (q : Approx b h ν u V)
    {R : (Space × Space) × Ξ → ArrayR} (c : Continuous R) :
    Observation P F (prob Q) (history Q F)
      (fun i ω => ((path u ω,path (V (φ i)) ω),X ω))
      (fun z => ((path u (old Q z),addedPath Q z),Y z)) Prod.fst (increasing φ) R
      (fun _ => u) (V ∘ φ) (Inclusion.field (old Q) u) (difference Q) := by
  have o := j.observation s q (R:=getSecond) continuous_snd.snd
  exact ⟨continuous_fst,c,o.diverges,l,o.before,o.after⟩

/-- Both records, both fields, and all rational marked boxes are kept as
auxiliary coordinates, even when using just one of the integration arrays. -/
theorem FullLaw.drivers
    {X₁ X₂ : Ω → ArrayR × Ξ} {Y₁ Y₂ : Sample Q → ArrayR × Ξ}
    (l : FullLaw P u V φ Q (fun ω => (X₁ ω,X₂ ω)) (fun z => (Y₁ z,Y₂ z)))
    (j : Joint P u V A₁ A₂ Q φ) (s : SchemePath d .power γ μ Z u) (q : Approx b h ν u V) :
    let before := fun i ω => ((path u ω,path (V (φ i)) ω),X₁ ω,X₂ ω)
    let after := fun z => ((path u (old Q z),addedPath Q z),Y₁ z,Y₂ z)
    Observation P F (prob Q) (history Q F) before after Prod.fst (increasing φ)
      (fun x => x.2.1.1) (fun _ => u) (V ∘ φ) (Inclusion.field (old Q) u) (difference Q) ∧
    Observation P F (prob Q) (history Q F) before after Prod.fst (increasing φ)
      (fun x => x.2.2.1) (fun _ => u) (V ∘ φ) (Inclusion.field (old Q) u) (difference Q) := by
  exact ⟨l.observation j s q continuous_snd.fst.fst,
    l.observation j s q continuous_snd.snd.fst⟩


end SHEUnified.TriHeat
end
