import L43.Joint

/-! Supply the full-line evolution from the zero-length insertion table.
All remaining positivity and order requirements involve finite bands. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11.Restart43
open Unified Unified.Stable Unified.Tail Unified.Theory10 Unified.Conv Unified.Couple.Lip
open SHEUnified.R2
open scoped Unified.Conv
set_option maxHeartbeats 1200000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T s h l : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {L : ℝ} {c u v : ℝ≥0 → Ω → ℝ → ℝ} (hc : Multiplier F U c L)
    {ξ ν : Ω → FiniteMeasure ℝ} {Y : ℝ≥0 → Ω → FiniteMeasure ℝ}
    [F.IsComplete P] [F.IsRightContinuous]

open Unified.DotTakeover.L44

open Unified.DotTakeover Unified.Theory10.Window
variable {G : Set (ℝ≥0 × ℝ)} {r : List Stage} {z : Stage} {I : ℝ × ℝ}
    {X : ℝ≥0 → Law Ω} {q : Emission Ω}
open Unified.Theory11.BandClosure

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem no_table {O : Option (ℝ × ℝ)}
    (h : StableEvolution D O T c v ν (.inserted .empty (noneInserted F)) Y) :
    StableEvolution D O T c v ν .empty Y := by
  have hg : givenField (T := T) O ν (.inserted .empty (noneInserted F)) =
      givenField (F := F) (T := T) O ν .empty := by
    funext ω p
    simp [givenField,beforeInput,Finset.univ_eq_empty]
  have hr : givenStart (T := T) O ν (.inserted .empty (noneInserted F)) =
      givenStart (F := F) (T := T) O ν .empty := by
    funext s φ ω
    simp [givenStart,givenValue,impulseRead,Finset.univ_eq_empty]
  simpa only [StableEvolution,hg,hr] using h

include hu hb hc in
theorem free_no_source (hy : Measurable[F 0] ν) (hn : ∀ s ω y, 0 ≤ c s ω y)
    (pos : NeedsPositive D T U c L ν (noneInserted F)) :
    ∃ v Y, StableEvolution D none T c v ν .empty Y := by
  have hbnd : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ,
      0 ≤ c p.1 ω p.2 ∧ c p.1 ω p.2 ≤ L ∧ (p.2 ∉ U → c p.1 ω p.2 = 0) := by
    filter_upwards with ω
    filter_upwards with p
    exact ⟨hn _ _ _,(le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hc.bound p.1 ω p.2),hc.supp _ _ _⟩
  obtain ⟨v,Y,h⟩ := free_evolution_of_prior D hu hb (noneInserted F) hc.pred hc.nonneg hbnd hy pos
  exact ⟨v,Y,no_table D h⟩

include hu hb hc in
theorem expanded_from_bands (plan : Plan G r T)
    (hx : Measurable[F 0] ξ) (hy : Measurable[F 0] ν) (h0 : under P ξ ν)
    (hs : ∀ᵐ ω ∂P, ∀ᵐ x ∂(ξ ω).toMeasure, ((0 : ℝ≥0),x) ∈ G)
    (hn : ∀ s ω y, 0 ≤ c s ω y)
    (pos : NeedsPositive D T U c L ν (noneInserted F))
    (small : ∀ z ∈ r, ZeroOrder (Shift.prm D z.cut) z.domain z.length U (L44.later z.cut c)) :
    ∃ u v X Y, StableEvolution D none T c v ν .empty Y ∧ Run D G r T U c u v ξ X Y ∧
      (Integrable (fun ω => ((ξ ω).mass : ℝ)) P → Root45 P a.val T c v →
        Result45 D G r T c u ξ X) := by
  obtain ⟨v,Y,hv⟩ := free_no_source D hu hb hc hy hn pos
  obtain ⟨u,X,hX,hr⟩ := expanded_regular D hu hb hc plan hx h0 hs hv small
  exact ⟨u,v,X,Y,hv,hX,hr⟩

end Unified.Theory11.Restart43
#print axioms Unified.Theory11.Restart43.expanded_from_bands
