import L43.MassRead62
import L13RankFacts17

/-! Use the same finite-rank input lemmas on the initial noise and on
its deterministic shifts. All restarts are supplied by the L45 proof. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11.Merge43
open Unified Unified.Stable Unified.Theory10 Unified.Theory10.Window
open SHEUnified.R2 Unified.Theory07.Killing Unified.DotTakeover Unified.DotTakeover.L44
open Unified.Conv Unified.Couple.Lip Unified.Group16Stop Unified.LinearInputs16
open Unified.Theory11.BandClosure
open scoped Unified.Conv
set_option maxHeartbeats 850000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} {D : MarkedPRM a P F}
    {U : Set ℝ} {c u v : ScalarField Ω} {T t : ℝ≥0} {L : ℝ}
    {ξ ν : Law Ω} {X Y : ℝ≥0 → Law Ω} {G : Set (ℝ≥0 × ℝ)} {r : List Stage}
    {z : Stage} {I : ℝ × ℝ} {W : WhiteNoise P F} {R : Noise45 Ω}
    [F.IsComplete P] [F.IsRightContinuous]
open Unified.Theory11.White43 OrderChain OrderChain.StabilityB

structure RankFacts (W : WhiteNoise P F) : Prop where
  read : ∀ k, Bridge.GraphRead (Smooth.frame k) W
  heat : ∀ k, Bridge.HeatInputs (Smooth.frame k) P F
  pastRows : ∀ k, Bridge.PastRows (Smooth.frame k) W

theorem rank_shift (W : WhiteNoise P F) (z : Stage) (hz : z.domain.1 < z.domain.2)
    (pc : PredictableField F c) (hL : 0 ≤ L) (hc : ∀ s ω y, ‖c s ω y‖ ≤ L)
    (h : RankFacts (Shift.white W z.cut)) : Comparisons45 W T z c := by
  have hI : ValidDomain (some z.domain) := by
    rintro I e
    exact (Option.some.inj e) ▸ hz
  have p : PredictableField (restart F z.cut) (L44.later z.cut c) :=
    Shift.realField (τ := fun _ => z.cut) (isStoppingTime_const F z.cut) pc
  have b : ∀ s ω y, ‖L44.later z.cut c s ω y‖ ≤ L := fun s => hc (z.cut+s)
  exact ⟨hI,projected (Shift.white W z.cut) hI valid_line45 (subset_univ _) p hL b
    h.read (fun k => Bridge.coordinatePair (Smooth.frame k) P (restart F z.cut)) h.heat h.pastRows⟩

theorem white_one (hp : Plan G r T)
    (hz : ∀ z ∈ r, z.domain.1 < z.domain.2)
    (hx : Measurable[F 0] ξ) (h0 : under P ξ ν)
    (hs : ∀ᵐ ω ∂P, ∀ᵐ x ∂(ξ ω).toMeasure, ((0 : ℝ≥0),x) ∈ G)
    (pc : PredictableField F c) (hL : 0 ≤ L) (hc : ∀ s ω y, ‖c s ω y‖ ≤ L)
    (hy : states W T full_line ν (noneInserted F) c v Y)
    (hv : actual_prefix W T (spatialDomain none) (stableHeat none)
      (onD (spatialDomain none) c) v (white_start full_line ν (noneInserted F)))
    (shifted : ∀ z ∈ r, RankFacts (Shift.white W z.cut)) :
    ∃ u X, WhiteRun45 W G r T c u v ξ X Y ∧ Square P T univ u ∧
      (Integrable (fun ω => ((ξ ω).mass : ℝ)) P → Root45 P 2 T c v →
        Backward P F (WhiteRead45 W) G r T c u v ξ ν X Y) := by
  have eq : equation W T full_line ν (noneInserted F) c v :=
    (physical_iff W (stable_heat_restricts none) (restrict_multiplier none pc hL hc)).mpr hv
  obtain ⟨u,X,g,hsq,h⟩ := white_from_one45 hp hx h0 hs pc hL hc hy eq
    (fun z he => rank_shift W z (hz z he) pc hL hc (shifted z he))
  exact ⟨u,X,g,hsq,fun hi hr => collect (h hi hr)⟩

theorem white_no_source (W : WhiteNoise P F) (hp : Plan G r T)
    (hz : ∀ z ∈ r, z.domain.1 < z.domain.2)
    (hx : Measurable[F 0] ξ) (hy : Measurable[F 0] ν)
    (h0 : under P ξ ν) (hs : ∀ᵐ ω ∂P, ∀ᵐ x ∂(ξ ω).toMeasure, ((0 : ℝ≥0),x) ∈ G)
    (pc : PredictableField F c) (hL : 0 ≤ L) (hc : ∀ s ω y, ‖c s ω y‖ ≤ L)
    (base : RankFacts W) (shifted : ∀ z ∈ r, RankFacts (Shift.white W z.cut)) :
    ∃ u v X Y,
      actual_prefix W T (spatialDomain none) (stableHeat none)
        (onD (spatialDomain none) c) v (white_start full_line ν (noneInserted F)) ∧
      states W T full_line ν (noneInserted F) c v Y ∧
      WhiteRun45 W G r T c u v ξ X Y ∧ Square P T univ u ∧
      (Integrable (fun ω => ((ξ ω).mass : ℝ)) P → Root45 P 2 T c v →
        Backward P F (WhiteRead45 W) G r T c u v ξ ν X Y) := by
  have cmp := projected W full_line full_line (Subset.refl _) pc hL hc
    base.read (fun k => Bridge.coordinatePair (Smooth.frame k) P F) base.heat base.pastRows (T:=T)
  obtain ⟨u,v,X,Y,hv,hY,g,hsq,h⟩ := white_from_initial45 W hp hx hy h0 hs pc hL hc cmp
    (fun z he => rank_shift W z (hz z he) pc hL hc (shifted z he))
  exact ⟨u,v,X,Y,(physical_iff W (stable_heat_restricts none)
    (restrict_multiplier none pc hL hc)).mp hv,hY,g,hsq,fun hi hr => collect (h hi hr)⟩

end Unified.Theory11.Merge43
#print axioms Unified.Theory11.Merge43.white_one
#print axioms Unified.Theory11.Merge43.white_no_source
