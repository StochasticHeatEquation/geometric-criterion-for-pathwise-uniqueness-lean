import STV8DriverFront
import DS5GateS25Family09

/-! Uniform all-label R25 front with the R16 seed. The two times,
the physical cut, the selected exit and its conditional bound are
unchanged. In particular no second measurable selection is required. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Unified.Local16.Strong Unified.Theory07.Killing
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open SHEUnified.Group19.Killed (Right FixedPull)
open DS5.Success.V8 (pullMass transported_edits)
open Group06.Disjoint
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.RealRows.Sign
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 220000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
open DS5.Config (Sample probLaw driver)
open SHEClosed.Actual.Tight.Series (MarkedPath)
open DS5.Gate09 (seed)
open DS5.Grid DS5.Detection
open SHEUnified.PairFive (labels)
open RectangleScreen (Label)
open Unified.Local16
set_option synthInstance.maxSize 840

theorem physical_front {C L γ : ℝ} (j : Stable.Index) (μ : State) (hL : 0 < L)
    (hγ : 1/(j.val:ℝ) ≤ γ) (hγ' : γ < 1) {I : ℕ} (hi : 3 ≤ I) (hc : 0 < C) :
    let k := growthHeightExponent j.val γ
    ∃ ε b A₀ p₀ : ℝ, ∃ he : 0 < ε, ε < 1 ∧ 0 < b ∧ 0 < A₀ ∧ 0 < p₀ ∧
      ∀ N : ℕ, 1 ≤ N → ∀ ξ R : ℝ, 0 < ξ → 0 < R →
        (s (I*N)) = (s I)^N ∧ (s (I*N)) ≤ 1/8 ∧
        ∃ reg : Fixed j.val, Room reg ξ R ∧
        (∃ X u, MarkedPath (driver j) reg.scheme γ μ X u) ∧
        ∀ {X : Paths.Process (Sample j)} {u : Paths.Field (Sample j)},
          MarkedPath (driver j) reg.scheme γ μ X u →
          ∀ {β : ℝ} {w : Label (s (I*N)) → Sample j → ℝ}
          (E : DS5.RealRows.Eligible (DS5.Config.F j) X w k β L (s I) C N),
          ∀ {q H K A : ℝ}, 2 < q → 0 < K → A₀ ≤ A → ∀ hA : 0 ≤ A,
          ∃ (δ : labels (s (I*N)) → Sample j → State) (cut : labels (s (I*N)) → Set (Sample j)),
          ∀ i : labels (s (I*N)),
          let u₀ := seed (probLaw j) q H K hA E (s_pos (I*N)) i
          Measurable[DS5.Config.F j u₀.t] (δ i) ∧ Gate u₀ he X (δ i) (cut i) k b 0 p₀ := by
  intro k
  obtain ⟨ε,b,A₀,p₀,he,lt,hb,pos,hp₀,run⟩ :=
    DS5.Gate09.physical_marked_tickets j μ hL hγ hγ' hi hc
  refine ⟨ε,b,A₀,p₀,he,lt,hb,pos,hp₀,?_⟩
  intro N hn ξ R hξ hR
  obtain ⟨pow,sm,reg,room,ex,info⟩ := run N hn ξ R hξ hR
  refine ⟨pow,sm,reg,room,ex,?_⟩
  intro X x sol β w E q H K A hq hk cap hA
  obtain ⟨δ,S,data⟩ := info sol E hq hk cap
  refine ⟨δ,S,fun i => ?_⟩
  obtain ⟨_,md,_,_,mc,inside,good,early⟩ := data i
  exact ⟨md,gate_of_selected (base:=seed (probLaw j) q H K hA E (s_pos (I*N)) i) (he:=he) hb mc inside good early⟩

end DS5.RealRows.Sign
#print axioms DS5.RealRows.Sign.physical_front

