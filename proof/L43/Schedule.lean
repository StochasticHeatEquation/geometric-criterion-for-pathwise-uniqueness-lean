import L43.Whole
import L44.Entry
import L44.PriorRun

/-! Restart the same full-line solution throughout the finite schedule.
The remaining order hypotheses concern bounded panels of marks only. -/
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

include hu hb hc in
theorem restart_data (g : Whole D T U c v Y) (hle : z.last ≤ T)
    (small : ZeroOrder (Shift.prm D z.cut) z.domain z.length U (L44.later z.cut c)) :
    RestartData D z U c v Y :=
  ⟨free_restarts D hu hb hc g hle,
    fun _ d => finite_zero _ hu hb (later_multiplier z.cut hc) d small⟩

include hu hb hc in
theorem from_whole (plan : Plan G r T)
    (hx : Measurable[F 0] ξ) (hy : Adapted F Y) (h0 : under P ξ (Y 0))
    (hs : ∀ᵐ ω ∂P, ∀ᵐ x ∂(ξ ω).toMeasure, ((0 : ℝ≥0),x) ∈ G)
    (g : Whole D T U c v Y)
    (small : ∀ z ∈ r, ZeroOrder (Shift.prm D z.cut) z.domain z.length U (L44.later z.cut c)) :
    ∃ u X, Run D G r T U c u v ξ X Y :=
  killed_jump_expanded_realization D hu hb hc plan hx hy h0 hs
    (fun z hz => restart_data D hu hb hc g (plan.le hz) (small z hz))

include hu hb hc in
theorem from_prior (plan : Plan G r T)
    (hx : Measurable[F 0] ξ) (hy : Adapted F Y) (h0 : under P ξ (Y 0))
    (hs : ∀ᵐ ω ∂P, ∀ᵐ x ∂(ξ ω).toMeasure, ((0 : ℝ≥0),x) ∈ G)
    (g : Whole D T U c v Y) (hn : ∀ s ω y, 0 ≤ c s ω y)
    (small : ∀ z ∈ r, ∀ η, PairData (restart F z.cut) P z.domain z.length η (Y z.cut) 0 0 →
      EmptyComparison (Shift.prm D z.cut) z.domain z.length U (L44.later z.cut c) L η (Y z.cut)) :
    ∃ u X, Run D G r T U c u v ξ X Y :=
  expanded_of_prior D hu hb hc plan hx hy h0 hs hn
    (fun z hz => ⟨free_restarts D hu hb hc g (plan.le hz),small z hz⟩)

end Unified.Theory11.Restart43
#print axioms Unified.Theory11.Restart43.from_whole
#print axioms Unified.Theory11.Restart43.from_prior
