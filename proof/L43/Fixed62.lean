import L43.WhiteRun62

/-! The fixed-domain conclusions with the remaining three projection
identifications, including actual density and finite impulse sources. -/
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

theorem same_white {n j : ℕ} {B : Inserts F n} {B' : Inserts F j} {q r : Emission Ω}
    {O O' : Option (ℝ × ℝ)} (W : WhiteNoise P F) (hO : ValidDomain O) (hR : ValidDomain O')
    (hsub : spatialDomain O ⊆ spatialDomain O')
    (pc : PredictableField F c) (hL : 0 ≤ L) (hc : ∀ s ω z, ‖c s ω z‖ ≤ L)
    (facts : RankFacts W)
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
  coupled W hO hR hsub pc hL hc facts.read
    (fun k => Bridge.coordinatePair (Smooth.frame k) P F) facts.heat facts.pastRows
    hx hy hxd hyd h0 hs hs' hi hq hr sq sr dq dr qo

theorem killed_white {j : ℕ} {r : Emission Ω} (W : WhiteNoise P F) (hk : ValidDomain (some I))
    (pc : PredictableField F c) (hL : 0 ≤ L) (hc : ∀ s ω z, ‖c s ω z‖ ≤ L)
    (facts : RankFacts W)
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
  killed_whole W hk pc hL hc facts.read
    (fun k => Bridge.coordinatePair (Smooth.frame k) P F) facts.heat facts.pastRows
    hx hy hxd h0 B' hr sr hp

end Unified.Theory11.Merge43
#print axioms Unified.Theory11.Merge43.same_white
#print axioms Unified.Theory11.Merge43.killed_white
