import KilledLink45
import L44.Entry
import L44.PriorRun

/-! Both upstream packages of L44 give the same physical Run.
The moment assumptions enter only after construction of this Run. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.DotTakeover.L44
open Unified Unified.Stable Unified.Theory10 Unified.Theory10.Window
open SHEUnified.R2
open Unified.Theory07.Killing (Wiener)
set_option maxHeartbeats 1200000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} {D : MarkedPRM a P F}
    {U : Set ℝ} {c u v : ℝ≥0 → Ω → ℝ → ℝ} {T : ℝ≥0} {L : ℝ}
    {ξ : Law Ω} {X Y : ℝ≥0 → Law Ω} {G : Set (ℝ≥0 × ℝ)} {r : List Stage}
    {z : Stage} [F.IsComplete P] [F.IsRightContinuous]

omit [F.IsComplete P] [F.IsRightContinuous] in
/-- Use exactly the field, deterministic cut and PRM selected by the
original comparison. No second realization of the free equation. -/
theorem Whole.of_shift45 (hc : Multiplier F U c L)
    (h : StableEvolution (Shift.prm D z.cut) none z.length
      (later z.cut c) (later z.cut v) (Y z.cut) .empty (later z.cut Y)) :
    Whole (Shift.prm D z.cut) z.length U (later z.cut c) (later z.cut v)
      (later z.cut Y) :=
  Whole.of_evolution45 h (later_multiplier z.cut hc)
    (EventuallyEq.of_eq (by simp [later]))

theorem RestartData.of_zero45 (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    (hc : Multiplier F U c L)
    (free : Whole (Shift.prm D z.cut) z.length U (later z.cut c)
      (later z.cut v) (later z.cut Y))
    (small : ZeroOrder (Shift.prm D z.cut) z.domain z.length U (later z.cut c)) :
    RestartData D z U c v Y :=
  ⟨free,fun _ d => finite_zero (Shift.prm D z.cut) hu hb
    (later_multiplier z.cut hc) d small⟩

theorem expanded_zero45 (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    (hc : Multiplier F U c L) (hp : Plan G r T)
    (hx : Measurable[F 0] ξ) (hy : Adapted F Y) (h0 : under P ξ (Y 0))
    (hs : ∀ᵐ ω ∂P, ∀ᵐ x ∂(ξ ω).toMeasure, ((0:ℝ≥0),x) ∈ G)
    (free : ∀ z ∈ r, Whole (Shift.prm D z.cut) z.length U (later z.cut c)
      (later z.cut v) (later z.cut Y))
    (small : ∀ z ∈ r, ZeroOrder (Shift.prm D z.cut) z.domain z.length U (later z.cut c))
    (hi : Integrable (fun ω => ((ξ ω).mass : ℝ)) P)
    (hr : Root45 P a.val T c v) :
    ∃ u X, Run D G r T U c u v ξ X Y ∧ Result45 D G r T c u ξ X :=
  expanded45 (D := D) hu hb hc hp hx hy h0 hs
    (fun z hz => RestartData.of_zero45 hu hb hc (free z hz) (small z hz)) hi hr

theorem expanded_prior45 (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    (hc : Multiplier F U c L) (hp : Plan G r T)
    (hx : Measurable[F 0] ξ) (hy : Adapted F Y) (h0 : under P ξ (Y 0))
    (hs : ∀ᵐ ω ∂P, ∀ᵐ x ∂(ξ ω).toMeasure, ((0:ℝ≥0),x) ∈ G)
    (hn : ∀ s ω y, 0 ≤ c s ω y)
    (inputs : ∀ z ∈ r, PriorRestart D z U c v Y L)
    (hi : Integrable (fun ω => ((ξ ω).mass : ℝ)) P)
    (hr : Root45 P a.val T c v) :
    ∃ u X, Run D G r T U c u v ξ X Y ∧ Result45 D G r T c u ξ X := by
  obtain ⟨u,X,g⟩ := expanded_of_prior D hu hb hc hp hx hy h0 hs hn inputs
  exact ⟨u,X,g,g.regular45 hp hc hi hr⟩

omit [F.IsComplete P] [F.IsRightContinuous] in
/-- Conditional survival on the original graph and the all-earlier-times
bound for the same integral and the regularized mass. -/
theorem Result45.terminal45 (h : Result45 D G r T c u ξ X) (t : ℝ≥0) (ht : t ≤ T) :
    P[regular45 X T t | F 0] =ᵐ[P] (fun ω =>
      ∫ x, Wiener.real {w : Traj | ∀ q ≤ t, (q,x+w q) ∈ G} ∂(ξ ω).toMeasure) ∧
    ∃ A J, CalendarOf45 A G r T ∧ stable45 D (integrand45 t c u (A.weight t)) J ∧
      (∀ s ω y, (s,y) ∉ G → integrand45 t c u (A.weight t) s ω y = 0) ∧
      Terminal45 P F ξ X t (A.weight t) J ∧
      (∀ s ≤ t, P[regular45 X T t | F s] =ᵐ[P] pair45 X (A.weight t) s) ∧
      ∀ᵐ ω ∂P, plus45 ξ (A.weight t) J t ω = regular45 X T t ω ∧
        ∀ s ≤ t, 0 ≤ plus45 ξ (A.weight t) J s ω ∧
          plus45 ξ (A.weight t) J s ω ≤ regular45 X T s ω := by
  obtain ⟨A,hA,_,hR,hS,hM⟩ := h
  obtain ⟨J,hJ,hF,hB⟩ := hR.simultaneous t ht
  exact ⟨(condExp_congr_ae (hR.version t ht).symm).trans (hM t ht),
    A,J,hA,hJ,hS t ht,hF,fun s hs => hR.conditional45 hs ht,hB⟩

end Unified.DotTakeover.L44
