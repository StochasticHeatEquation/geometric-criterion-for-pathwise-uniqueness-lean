import L44.CutGraphs
import L44.Finite
import L43.Joint

/-! Transfer of support and Wiener pairings to an enlarged graph.
The calendar continues to describe the graph with old values at cuts. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.DotTakeover.L44
open Unified Unified.Stable Unified.Tail Unified.Theory10 Unified.Conv Unified.Couple.Lip
open SHEUnified.R2
open Unified.Theory07.Killing (Wiener Wiener_brownian)
open scoped Unified.Conv
set_option maxHeartbeats 1200000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {L δ M : ℝ} {c u v : ℝ≥0 → Ω → ℝ → ℝ} (hc : Multiplier F U c L)
    {I : ℝ × ℝ} {ξ ν : Ω → FiniteMeasure ℝ} {q r : Ω × ℝ≥0 × ℝ → ℝ}

open Unified.Theory10.Window
variable {G H : Set (ℝ≥0 × ℝ)} {C : Set ℝ≥0} {steps : List Stage} {X Y : ℝ≥0 → Law Ω}

theorem Run.enlarge (g : Run D G steps T U c u v ξ X Y)
    (h : ∀ t ≤ T, ∀ x, (t,x) ∈ G → (t,x) ∈ H) : Run D H steps T U c u v ξ X Y :=
  { g with supported := fun t ht => (g.supported t ht).mono fun _ ho =>
      ho.mono fun x hx => h t ht x hx }

structure NewCuts (G H : Set (ℝ≥0 × ℝ)) (T : ℝ≥0) (C : Set ℝ≥0) : Prop where
  finite : C.Finite
  positive : C ⊆ Ioc 0 T
  larger : G ⊆ H
  elsewhere : ∀ t ∉ C, ∀ y : ℝ, (t,y) ∈ H → (t,y) ∈ G

def Transferred (G H : Set (ℝ≥0 × ℝ)) (steps : List Stage) (T : ℝ≥0)
    (c u : ℝ≥0 → Ω → ℝ → ℝ) (ξ : Law Ω) (X : ℝ≥0 → Law Ω) : Prop :=
  ∃ A, CalendarOf45 A G steps T ∧ Assembled45 P F A (stable45 D) T c u ξ X ∧
    Regular45 P F A (stable45 D) T c u ξ X ∧
    (∀ t ≤ T, ∀ s ω y, (s,y) ∉ H → integrand45 t c u (A.weight t) s ω y = 0) ∧
    ∀ t ≤ T, P[RegularizedBounds.mass X t | F 0] =ᵐ[P] fun ω =>
      ∫ x, Wiener.real {w : Traj | ∀ q ≤ t, (q,x+w q) ∈ H} ∂(ξ ω).toMeasure

theorem transfer_result (hp : Plan G steps T) (e : NewCuts G H T C)
    (hh : Result45 D G steps T c u ξ X) : Transferred D G H steps T c u ξ X := by
  obtain ⟨A,hA,ag,rr,hs,he⟩ := hh
  refine ⟨A,hA,ag,rr,fun t ht s ω y hy => hs t ht s ω y (mt (@e.larger (s,y)) hy),?_⟩
  intro t ht
  refine (he t ht).trans ?_
  filter_upwards with ω
  exact integral_congr_ae (ae_of_all _ fun x =>
    hp.cutGraphsReal e.finite e.positive e.larger e.elsewhere x t)

variable [F.IsComplete P] [F.IsRightContinuous]

include hu hb hc in
theorem enlarged_from_facts (hp : Plan G steps T) (e : NewCuts G H T C)
    (hx : Measurable[F 0] ξ) (h0 : under P ξ ν)
    (hs : ∀ᵐ ω ∂P, ∀ᵐ x ∂(ξ ω).toMeasure, ((0 : ℝ≥0),x) ∈ H)
    (g : StableEvolution D none T c v ν .empty Y)
    (hn : ∀ t ω x, 0 ≤ c t ω x)
    (small : ∀ z ∈ steps, LocalFacts (Shift.prm D z.cut) z.domain z.length U L (later z.cut c)) :
    ∃ u X, Run D G steps T U c u v ξ X Y ∧ Run D H steps T U c u v ξ X Y ∧
      (Integrable (fun ω => ((ξ ω).mass : ℝ)) P → Root45 P a.val T c v →
        Transferred D G H steps T c u ξ X) := by
  have hz : (0 : ℝ≥0) ∉ C := fun h => lt_irrefl _ (e.positive h).1
  obtain ⟨u,X,h,reg⟩ := Unified.Theory11.Restart43.expanded_regular D hu hb hc hp hx h0
    (hs.mono fun _ h => h.mono fun x hy => e.elsewhere 0 hz x hy) g
    (fun z hm => zero_from_bounded _ (bounded_from_facts _ hu hb (later_multiplier z.cut hc)
      (fun _ _ _ => hn ..) (small z hm)))
  exact ⟨u,X,h,h.enlarge D (fun _ _ _ h' => e.larger h'),
    fun hi hr => transfer_result D hp e (reg hi hr)⟩

end Unified.DotTakeover.L44
#print axioms Unified.DotTakeover.L44.Run.enlarge
#print axioms Unified.DotTakeover.L44.transfer_result
#print axioms Unified.DotTakeover.L44.enlarged_from_facts
