import L43.Schedule
import SHEUnified.R2.OpeningMass
import KilledLink45
import KilledEntry45

/-! Integration of the finite-stage and mass conclusions. The moment
assumptions appear only in the implication for the mass process. -/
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

theorem free_initial (g : StableEvolution D none T c v ν .empty Y) :
    Y 0 =ᵐ[P] ν := by
  apply opening_state_eq D g
  intro φ _ _ _
  filter_upwards with ω
  exact (massRead_now 0 φ (ν ω)).symm

include hu hb hc in
theorem expanded_regular (plan : Plan G r T)
    (hx : Measurable[F 0] ξ) (h0 : under P ξ ν)
    (hs : ∀ᵐ ω ∂P, ∀ᵐ x ∂(ξ ω).toMeasure, ((0 : ℝ≥0),x) ∈ G)
    (g : StableEvolution D none T c v ν .empty Y)
    (small : ∀ z ∈ r, ZeroOrder (Shift.prm D z.cut) z.domain z.length U (L44.later z.cut c)) :
    ∃ u X, Run D G r T U c u v ξ X Y ∧
      (Integrable (fun ω => ((ξ ω).mass : ℝ)) P → Root45 P a.val T c v →
        Result45 D G r T c u ξ X) := by
  have hν := free_initial D g
  have ho : under P ξ (Y 0) := by
    filter_upwards [h0,hν] with ω hw he
    rwa [he]
  obtain ⟨u,X,h⟩ := from_whole D hu hb hc plan hx g.1 ho hs
    (Whole.of_evolution45 g hc hν) small
  exact ⟨u,X,h,fun hi hr => h.regular45 plan hc hi hr⟩

include hu hb hc in
theorem expanded_regular_of_prior (plan : Plan G r T)
    (hx : Measurable[F 0] ξ) (h0 : under P ξ ν)
    (hs : ∀ᵐ ω ∂P, ∀ᵐ x ∂(ξ ω).toMeasure, ((0 : ℝ≥0),x) ∈ G)
    (g : StableEvolution D none T c v ν .empty Y)
    (hn : ∀ s ω y, 0 ≤ c s ω y)
    (small : ∀ z ∈ r, ∀ η, PairData (restart F z.cut) P z.domain z.length η (Y z.cut) 0 0 →
      EmptyComparison (Shift.prm D z.cut) z.domain z.length U (L44.later z.cut c) L η (Y z.cut)) :
    ∃ u X, Run D G r T U c u v ξ X Y ∧
      (Integrable (fun ω => ((ξ ω).mass : ℝ)) P → Root45 P a.val T c v →
        Result45 D G r T c u ξ X) := by
  have hν := free_initial D g
  have ho : under P ξ (Y 0) := by
    filter_upwards [h0,hν] with ω hw he
    rwa [he]
  obtain ⟨u,X,h⟩ := from_prior D hu hb hc plan hx g.1 ho hs
    (Whole.of_evolution45 g hc hν) hn small
  exact ⟨u,X,h,fun hi hr => h.regular45 plan hc hi hr⟩

include hu hb in
theorem fixed_regular (data : PairData F P I T ξ ν 0 q)
    (pc : PredictableField F c) (hL : 0 ≤ L)
    (hbound : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ,
      0 ≤ c p.1 ω p.2 ∧ c p.1 ω p.2 ≤ L ∧ (p.2 ∉ U → c p.1 ω p.2 = 0))
    (small : 0 < T → ∀ d, Multiplier F U d L → (∀ s ω y, 0 ≤ d s ω y) →
      BoundedOrder D I T U d) :
    ∃ u v X Y,
      StableEvolution D (some I) T c u ξ (originalSources (.density .empty 0 data.left)) X ∧
      StableEvolution D none T c v ν (originalSources (.density .empty q data.right)) Y ∧
      (∀ s ≤ T, Ordered P T (X s) (Y s) u v) ∧ X 0 =ᵐ[P] ξ ∧ Y 0 =ᵐ[P] ν ∧
      (Integrable (fun ω => ((ξ ω).mass : ℝ)) P → Root45 P a.val T c v →
        Regular45 P F (Calendar45.fixed (openInterval I)) (stable45 D) T c u ξ X) := by
  obtain ⟨u,v,X,Y,hu',hv,ho,hx,hy⟩ :=
    original_stable_density D hu hb data pc hL hbound small
  refine ⟨u,v,X,Y,hu',hv,ho,hx,hy,?_⟩
  intro hi hr
  obtain ⟨ha,hb'⟩ := stable_density45 data.x data.left hu' hx pc hi ho hr
  exact hb'.regular ha

end Unified.Theory11.Restart43
#print axioms Unified.Theory11.Restart43.expanded_regular
#print axioms Unified.Theory11.Restart43.expanded_regular_of_prior
#print axioms Unified.Theory11.Restart43.fixed_regular
