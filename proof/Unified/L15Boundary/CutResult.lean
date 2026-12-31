import Unified.L15Boundary.CutPull

/-! The inequalities in the detection argument, including the earlier
cut on the positive event, with explicit uniform constants. -/

open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified
open Unified.Local16.Strong
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEUnified.PairFive.Restart
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
universe u
open SHEUnified.PairFive.Repair
open SHEUnified.Group19.Killed (Right FixedPull simultaneous)
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {q H a K A h b k c C c₂ C₂ p₀ : ℝ}
    {X : Paths.Process Ω} {θ η : Ω → Ω} {δ : Ω → State}
    {p n : Trial P F q H a K A h} {E : Type} [MeasurableSpace E]
    {N : ℝ≥0 → Ω → E} {sol : Family E} {μ : State}
    {L : Laws E} {ρ : Measure E} {f : Reader E}
    {α γ ξ R : ℝ} {reg : Fixed α}

structure CutResult (p n : Trial P F q H a K A h) (X : Paths.Process Ω)
    (θ : Ω → Ω) (c C U V : ℝ) : Prop where
  first : MeasurableSet (p.success c C)
  second : MeasurableSet (n.success c C)
  plus : ∀ᵐ w ∂P, P[p.hit c C | F p.t] w ≤ U * h^a * p.gate w
  minus : ∀ᵐ w ∂P, P[n.hit c C | F n.t] w ≤ U * h^a * n.gate w
  early : ∀ᵐ w ∂P, 0 < p.w w → V * h^a ≤ P[p.hit c C | F (p.t-h.toNNReal)] w
  gain : ∀ᵐ w ∂P, p.hit c C w = 1 →
    c * (1/2:ℝ)^H ≤ total (X 2 (θ w)) - total (X 2 w)
  pull : ∀ᵐ w ∂P.restrict p.cut, n.hit c C (θ w) = p.hit c C w

theorem EditsAt.result [F.IsComplete P] (e : EditsAt p n X N θ η δ b)
    (time : n.t = p.t) (hb : 0 < b) (hc : 0 < c) (hH : 0 < H) (hh : 0 < h)
    (hc₂ : 0 < c₂) (hp : 0 < p₀)
    (starts : ∀ᵐ w ∂P, 0 < p.w w → p₀ ≤ P[p.gate | F (p.t-h.toNNReal)] w)
    (out : LowerAt p X θ c C c₂) :
    CutResult p n X θ c C (terminalCost c H * A) (c₂*b*p₀) := by
  obtain ⟨mp,above⟩ := e.exit.read_lower hc hh out
  have mn := e.negative_meas time mp
  exact ⟨mp,mn,p.upper_on_cut hc hH hh mp e.exit.off,
    n.upper_on_cut hc hH hh mn (e.back time).off,
    (e.exit.lower hb hc₂ hp hh above starts).2,e.exit.end_gain hc hH hh C,e.hit time c C⟩

variable [StandardBorelSpace E]

/-- Only the lower conditional estimate on the actual positive restarted
pair, at the original elapsed duration. No assertion about later times
or the negative probability is required. -/
def UseLower (p : Trial P F q H a K A h) (μ : State) (X : Paths.Process Ω)
    (θ : Ω → Ω) (N : ℝ≥0 → Ω → E) (sol : Family E)
    (reg : Fixed α) (ξ R k b c C c₂ : ℝ) : Prop :=
  ∀ (ρ : Measure E) [IsProbabilityMeasure ρ] (L : Laws E) [IsMarkovKernel L] (f : Reader E),
    RepresentsFamily sol ρ L f →
    CenterRoom reg p.x ξ R →
    OrderedRestart P F p.t p.cut μ X θ id (N p.t) ρ f →
    MeasuredStart p X θ id k b → LowerAt p X θ c C c₂

theorem UsesTransfer.lower
    (s : UsesTransfer p μ X θ id N sol reg ξ R k b c C c₂ C₂) :
    UseLower p μ X θ N sol reg ξ R k b c C c₂ := by
  intro ρ pr L kernel f rep room order start
  exact (s ρ L f rep room order start).lowerAt

structure CutSource (p n : Trial P F q H a K A h) (μ : State) (X : Paths.Process Ω)
    (N : ℝ≥0 → Ω → E) (sol : Family E) (reg : Fixed α) (θ η : Ω → Ω)
    (δ : Ω → State) (ξ R k b c C c₂ p₀ : ℝ) : Prop where
  edits : EditsAt p n X N θ η δ b
  profile : ∀ᵐ w ∂P.restrict p.cut, Profile p.x k A h (δ w) (X p.t w)
  starts : ∀ᵐ w ∂P, 0 < p.w w → p₀ ≤ P[p.gate | F (p.t-h.toNNReal)] w
  one : UseLower p μ X θ N sol reg ξ R k b c C c₂

theorem CutSource.result [F.IsComplete P]
    [IsProbabilityMeasure ρ] [IsMarkovKernel L]
    (s : CutSource p n μ X N sol reg θ η δ ξ R k b c C c₂ p₀)
    (time : n.t = p.t) (hb : 0 < b) (hc : 0 < c) (hH : 0 < H) (hh : 0 < h)
    (hc₂ : 0 < c₂) (hp : 0 < p₀)
    (room : Room reg ξ R) (reader : RepresentsFamily sol ρ L f)
    (law : Physical P F p.t μ X (N p.t) ρ f) :
    CutResult p n X θ c C (terminalCost c H * A) (c₂*b*p₀) := by
  have ordered := law.orderedRestart reader s.edits.edit.forward
    (unedited P (N p.t) p.mc) s.edits.exit.order
  have seed := s.edits.exit.measured hb hh s.profile ordered
  have out := s.one ρ L f reader (room.at_label p) ordered seed
  exact s.edits.result time hb hc hH hh hc₂ hp s.starts out

end SHEUnified.PairFive.Restart
