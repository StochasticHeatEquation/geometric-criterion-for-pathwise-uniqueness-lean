import DS5GateBefore09
import DS5ReadRows

/-! Select the cut with the L09 ticket before realizing a pair of trials. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Unified.Local16.Strong
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.RealRows
open DS5.Grid
open DS5.Gate09 (Ticket selected choose_before)
open Unified.DotTakeover.Zoom (flag)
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


open DS5.Cut (StartReading pre_success budget_of_stable budget_of_walsh)

theorem white_ticket [F.IsComplete P] [F.IsRightContinuous]
    {x : Paths.Field Ω} {V : WhiteNoise P F} {reg : Fixed 2} {B : ℝ}
    (ad : RootAux.Admissible 2 γ) (orig : WhitePath V reg.scheme γ μ X x)
    (hit : Ticket p X θ δ (.white V) k b B p₀)
    (D R : ℝ) (hq : 2 < q) (hk : 0 < K) :
    ∃ S : Set Ω, MeasurableSet[F p.t] S ∧
      (∀ᵐ z ∂P, z ∈ S → z ∈ selected p X θ δ (.white V) k b B ∧ θ z ≠ z) ∧
      (∀ᵐ z ∂P, 0 < p.w z → p₀ ≤ P[flag S | F (p.t-h.toNNReal)] z) ∧
      ∀ (u₀ n : Trial P F q H a K A h) (η : Ω → Ω) (J : ℕ) (hj : h = s J),
        u₀.t = p.t → u₀.x = p.x → u₀.w =ᵐ[P] p.w → (∀ᵐ z ∂P, z ∈ u₀.cut ↔ z ∈ S) →
        EditsAt u₀ n X (futureWhite V) θ η δ b →
        (∀ me : MeasurableSet (u₀.success (R⁻¹/2) R),
          FarPair.OnWalsh (u₀.label D hq hk (hj.symm ▸ s_pos J) me) V) →
        (∃ (Ξ : Type w) (_ : MeasurableSpace Ξ) (Q : Measure Ξ) (_ : IsProbabilityMeasure Q)
          (W : ℝ≥0 → Ξ → ℝ), IsBrownianReal W Q ∧ StartReading u₀ δ W Q J) →
        Before.{u,w} u₀ n X θ (futureWhite V) k b p₀ J := by
  obtain ⟨S,ms,sel,gate,applyRow⟩ := choose_before.{u,w} (E:=WhiteData) (b:=b) hit
  refine ⟨S,ms,sel,gate,?_⟩
  intro r n η J hj same pos pay cut edit driver read
  obtain ⟨Ξ,mΞ,Q,prob,W,hW,hread⟩ := read
  obtain ⟨ρ,pr,L,mL,f,rep,law⟩ := white_family.{u} reg ad
  have ord := (law orig r.t).orderedRestart rep edit.edit.forward
    (unedited P (futureWhite V r.t) r.mc) edit.exit.order
  have me := pre_success edit.exit ord edit.plusRight hj R
  have budget := budget_of_walsh (driver me)
  exact applyRow r n (futureWhite V) η J same pos pay cut edit
    ⟨Ξ,mΞ,Q,prob,W,hW,DS5.Cut.initial_of_budget budget hread⟩

theorem marked_ticket [F.IsComplete P] [F.IsRightContinuous]
    {x : Paths.Field Ω} {V : MarkedPRM j P F} {reg : Fixed j.val} {B : ℝ}
    (ad : RootAux.Admissible j.val γ) (orig : MarkedPath V reg.scheme γ μ X x)
    (hit : Ticket p X θ δ (.marked V) k b B p₀)
    (D R : ℝ) (hq : 2 < q) (hk : 0 < K) :
    ∃ S : Set Ω, MeasurableSet[F p.t] S ∧
      (∀ᵐ z ∂P, z ∈ S → z ∈ selected p X θ δ (.marked V) k b B ∧ θ z ≠ z) ∧
      (∀ᵐ z ∂P, 0 < p.w z → p₀ ≤ P[flag S | F (p.t-h.toNNReal)] z) ∧
      ∀ (u₀ n : Trial P F q H a K A h) (η : Ω → Ω) (J : ℕ) (hj : h = s J),
        u₀.t = p.t → u₀.x = p.x → u₀.w =ᵐ[P] p.w → (∀ᵐ z ∂P, z ∈ u₀.cut ↔ z ∈ S) →
        EditsAt u₀ n X (futureArray V) θ η δ b →
        (∀ me : MeasurableSet (u₀.success (R⁻¹/2) R),
          FarPair.OnStable (u₀.label D hq hk (hj.symm ▸ s_pos J) me) V) →
        (∃ (Ξ : Type w) (_ : MeasurableSpace Ξ) (Q : Measure Ξ) (_ : IsProbabilityMeasure Q)
          (W : ℝ≥0 → Ξ → ℝ), IsBrownianReal W Q ∧ StartReading u₀ δ W Q J) →
        Before.{u,w} u₀ n X θ (futureArray V) k b p₀ J := by
  obtain ⟨S,ms,sel,gate,applyRow⟩ := choose_before.{u,w} (E:=MarkedData) (b:=b) hit
  refine ⟨S,ms,sel,gate,?_⟩
  intro r n η J hj same pos pay cut edit driver read
  obtain ⟨Ξ,mΞ,Q,prob,W,hW,hread⟩ := read
  obtain ⟨ρ,pr,L,mL,f,rep,law⟩ := marked_family.{u} j reg ad
  have ord := (law orig r.t).orderedRestart rep edit.edit.forward
    (unedited P (futureArray V r.t) r.mc) edit.exit.order
  have me := pre_success edit.exit ord edit.plusRight hj R
  have budget := budget_of_stable (driver me)
  exact applyRow r n (futureArray V) η J same pos pay cut edit
    ⟨Ξ,mΞ,Q,prob,W,hW,DS5.Cut.initial_of_budget budget hread⟩

#print axioms white_ticket
#print axioms marked_ticket
end DS5.RealRows
