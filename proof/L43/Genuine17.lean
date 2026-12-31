import L43.Fixed62

/-! Both the unshifted comparison and each restarted comparison use the
actual finite-rank identifications on the prescribed white noise. -/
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

theorem rank_actual (W : WhiteNoise P F) : RankFacts W :=
  ⟨fun k => (Bridge.Owner17.allRanks W k).graph,
    fun k => (Bridge.Owner17.allRanks W k).heat,
    fun k => (Bridge.Owner17.allRanks W k).past⟩

theorem initial_white (W : WhiteNoise P F) (hp : Plan G r T)
    (hz : ∀ z ∈ r, z.domain.1 < z.domain.2)
    (hx : Measurable[F 0] ξ) (hy : Measurable[F 0] ν)
    (h0 : under P ξ ν) (hs : ∀ᵐ ω ∂P, ∀ᵐ x ∂(ξ ω).toMeasure, ((0 : ℝ≥0),x) ∈ G)
    (pc : PredictableField F c) (hL : 0 ≤ L) (hc : ∀ s ω y, ‖c s ω y‖ ≤ L) :
    ∃ u v X Y,
      actual_prefix W T (spatialDomain none) (stableHeat none)
        (onD (spatialDomain none) c) v (white_start full_line ν (noneInserted F)) ∧
      states W T full_line ν (noneInserted F) c v Y ∧
      WhiteRun45 W G r T c u v ξ X Y ∧ Square P T univ u ∧
      (Integrable (fun ω => ((ξ ω).mass : ℝ)) P → Root45 P 2 T c v →
        Backward P F (WhiteRead45 W) G r T c u v ξ ν X Y) :=
  white_no_source W hp hz hx hy h0 hs pc hL hc (rank_actual W)
    (fun z _ => rank_actual (Shift.white W z.cut))

theorem existing_white (hp : Plan G r T)
    (hz : ∀ z ∈ r, z.domain.1 < z.domain.2)
    (hx : Measurable[F 0] ξ) (h0 : under P ξ ν)
    (hs : ∀ᵐ ω ∂P, ∀ᵐ x ∂(ξ ω).toMeasure, ((0 : ℝ≥0),x) ∈ G)
    (pc : PredictableField F c) (hL : 0 ≤ L) (hc : ∀ s ω y, ‖c s ω y‖ ≤ L)
    (hy : states W T full_line ν (noneInserted F) c v Y)
    (hv : actual_prefix W T (spatialDomain none) (stableHeat none)
      (onD (spatialDomain none) c) v (white_start full_line ν (noneInserted F))) :
    ∃ u X, WhiteRun45 W G r T c u v ξ X Y ∧ Square P T univ u ∧
      (Integrable (fun ω => ((ξ ω).mass : ℝ)) P → Root45 P 2 T c v →
        Backward P F (WhiteRead45 W) G r T c u v ξ ν X Y) :=
  white_one hp hz hx h0 hs pc hL hc hy hv (fun z _ => rank_actual (Shift.white W z.cut))

theorem fixed_white {n j : ℕ} {B : Inserts F n} {B' : Inserts F j} {q r : Emission Ω}
    {O O' : Option (ℝ × ℝ)} (W : WhiteNoise P F) (hO : ValidDomain O) (hR : ValidDomain O')
    (hsub : spatialDomain O ⊆ spatialDomain O')
    (pc : PredictableField F c) (hL : 0 ≤ L) (hc : ∀ s ω z, ‖c s ω z‖ ≤ L)
    (hx : Measurable[F 0] ξ) (hy : Measurable[F 0] ν)
    (hxd : ∀ᵐ ω ∂P, ∀ᵐ z ∂(ξ ω).toMeasure, z ∈ spatialDomain O)
    (hyd : ∀ᵐ ω ∂P, ∀ᵐ z ∂(ν ω).toMeasure, z ∈ spatialDomain O')
    (h0 : ∀ᵐ ω ∂P, (ξ ω).toMeasure ≤ (ν ω).toMeasure)
    (hs : ∀ t ≤ T, SupportedAt P O B t) (hs' : ∀ t ≤ T, SupportedAt P O' B' t)
    (hi : OrderedImpulses P T B B')
    (hq : Density F P T q) (hr : Density F P T r)
    (sq : SquareSource P T q) (sr : SquareSource P T r)
    (dq : Carries P T O q) (dr : Carries P T O' r) (qo : Dominates P T q r) :
    ∃ u v X Y, evolves W T hO ξ B q c u ∧ evolves W T hR ν B' r c v ∧
      mixed_states W T hO ξ B q c u X ∧ mixed_states W T hR ν B' r c v Y ∧
      Fields P T O O' u v ∧
      (∀ t ≤ T, ∀ᵐ ω ∂P, (X t ω).toMeasure ≤ (Y t ω).toMeasure) ∧
      (∀ t ≤ T, ∀ᵐ ω ∂P, ∀ᵐ z ∂(X t ω).toMeasure, z ∈ spatialDomain O) ∧
      (∀ t ≤ T, ∀ᵐ ω ∂P, ∀ᵐ z ∂(Y t ω).toMeasure, z ∈ spatialDomain O') ∧
      ∀ t ≤ T, ∃ A A' : Ω → FiniteMeasure ℝ, Measurable[F t] A ∧ Measurable[F t] A' ∧
        (∀ᵐ ω ∂P, (A ω).toMeasure ≤ (A' ω).toMeasure) ∧
        (X t =ᵐ[P] fun ω => A ω + impulseAt B ω t) ∧
        (Y t =ᵐ[P] fun ω => A' ω + impulseAt B' ω t) :=
  same_white W hO hR hsub pc hL hc (rank_actual W)
    hx hy hxd hyd h0 hs hs' hi hq hr sq sr dq dr qo

theorem fixed_mass_white {j : ℕ} {r : Emission Ω} (W : WhiteNoise P F) (hk : ValidDomain (some I))
    (pc : PredictableField F c) (hL : 0 ≤ L) (hc : ∀ s ω z, ‖c s ω z‖ ≤ L)
    (hx : Measurable[F 0] ξ) (hy : Measurable[F 0] ν)
    (hxd : ∀ᵐ ω ∂P, ∀ᵐ z ∂(ξ ω).toMeasure, z ∈ spatialDomain (some I))
    (h0 : ∀ᵐ ω ∂P, (ξ ω).toMeasure ≤ (ν ω).toMeasure) (B' : Inserts F j)
    (hr : Density F P T r) (sr : SquareSource P T r)
    (hp : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, 0 ≤ r (ω,p)) :
    ∃ u v X Y, evolves W T hk ξ (noneInserted F) 0 c u ∧ evolves W T full_line ν B' r c v ∧
      states W T hk ξ (noneInserted F) c u X ∧ mixed_states W T full_line ν B' r c v Y ∧
      Fields P T (some I) none u v ∧
      (∀ t ≤ T, ∀ᵐ ω ∂P, (X t ω).toMeasure ≤ (Y t ω).toMeasure) ∧
      (Integrable (fun ω => ((ξ ω).mass : ℝ)) P → Root45 P 2 T c v →
        Regular45 P F (Calendar45.fixed (openInterval I)) (WhiteRead45 W) T c
          (onD (spatialDomain (some I)) u) ξ X) :=
  killed_white W hk pc hL hc (rank_actual W) hx hy hxd h0 B' hr sr hp

end Unified.Theory11.Merge43
