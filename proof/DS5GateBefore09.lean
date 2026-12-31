import DS5GatePair09
import DS5GateStrict09
import DS5GateEdit09
import DS5GateWhite09
import DS5GateMarked09
import DS5TrialRun

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Unified.Local16.Strong
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.Gate09
set_option maxHeartbeats 1400000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
universe u w
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {q H a K A h k b R c C U V : ℝ}
  {p n : Trial P F q H a K A h} {X : Paths.Process Ω} {θ η : Ω → Ω} {δ : Ω → State}
  {E : Type} {N : Ω → E} {μ : State} {r : ℝ≥0}
  {S T : Set Ω} {L : ℝ≥0}

open Unified.DotTakeover.Zoom (flag)
open DS5.Grid (Before)
open DS5.Cut (InitialMean)
open Unified.Couple Unified.Stable Unified.Local16 Unified.Theory07.Killing
variable {α d B p₀ : ℝ} {D : ClockRoot.Driver P F α}

theorem empty_ticket (zero : ∀ᵐ z ∂P, ¬ 0 < p.w z) :
    Ticket p X θ δ D k d B p₀ :=
  ⟨∅,(F p.t).measurableSet_empty,ae_of_all _ (fun _ h => False.elim h),
    zero.mono (fun _ hw h => False.elim (hw h))⟩

/-- Choose the physical cut first. For any realization of the two actual
    trials on that cut, the same displacement supplies the R14 profile
    and the original lower gate bound. Null deletions are allowed. -/
theorem choose_before (hit : Ticket p X θ δ D k d B p₀) :
    ∃ S : Set Ω, MeasurableSet[F p.t] S ∧
      (∀ᵐ z ∂P, z ∈ S → z ∈ selected p X θ δ D k d B ∧ θ z ≠ z) ∧
      (∀ᵐ z ∂P, 0 < p.w z → p₀ ≤ P[flag S | F (p.t-h.toNNReal)] z) ∧
      ∀ (r n : Trial P F q H a K A h) (fut : ℝ≥0 → Ω → E) (η : Ω → Ω) (J : ℕ),
        r.t = p.t → r.x = p.x → r.w =ᵐ[P] p.w → (∀ᵐ z ∂P, z ∈ r.cut ↔ z ∈ S) →
        EditsAt r n X fut θ η δ b →
        (∃ (Ξ : Type w) (_ : MeasurableSpace Ξ) (Q : Measure Ξ) (_ : IsProbabilityMeasure Q)
          (W : ℝ≥0 → Ξ → ℝ), IsBrownianReal W Q ∧ InitialMean r δ W Q J) →
        Before.{u,w} r n X θ fut k b p₀ J := by
  obtain ⟨S,ms,sel,gate⟩ := hit
  refine ⟨S,ms,sel,gate,?_⟩
  intro r n fut η J time pos weight cut edits mean
  refine ⟨⟨η,δ,edits,?_,mean⟩,gate_trim (p:=p) ms gate r time
    (weight.mono fun _ hw hw₀ => hw ▸ hw₀) (cut.mono fun _ he => he.mpr)⟩
  filter_upwards [ae_restrict_mem (F.le r.t _ r.mc),ae_restrict_of_ae cut,ae_restrict_of_ae sel]
    with z hz hc hs
  rw [time,pos]
  exact (hs (hc.mp hz)).1.2.2.2.2.1

#print axioms empty_ticket
#print axioms choose_before
end DS5.Gate09
