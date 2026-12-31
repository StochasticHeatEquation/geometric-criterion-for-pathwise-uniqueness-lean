import L43.PriorFromPair

/-! No order assumption for the band or for an auxiliary capped
equation remains. The two path identities are deterministic. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11.BandClosure
open Unified.Stable Unified.Tail SheTheorem Unified.Conv Unified.Couple.Lip
open Unified.Theory10 Unified.Group16Stop Unified.LinearInputs16
open scoped Unified.Conv
set_option maxHeartbeats 900000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {M : ℝ} (hm : 0 < M) {ε : ℕ → ℝ}
    {u v c : ℝ≥0 → Ω → ℝ → ℝ} {H : ℕ → ℝ≥0 → Ω → ℝ → ℝ}
    {L : ℝ} (A : Heat) (hc : Multiplier F U c L)
    {G : Ω → ℝ × ℝ → ℝ}
open SHEUnified.R2 Unified.Theory07.Killing
open Unified.DotTakeover.L44 (IdentityPair)

variable {n : ℕ} (I : Inserts F n) {ξ : Ω → FiniteMeasure ℝ}
    (K : ℝ × ℝ → ℝ → ℝ) (hk : Measurable (Function.uncurry K))
    (ha : ∀ T s y, ⇑(A.atom T s y) =ᵐ[volume] Theory10.Window.slab K T (s,y))
    (V : Theory10.Window)
variable [F.IsComplete P] [F.IsRightContinuous]
    {ν : Ω → FiniteMeasure ℝ} {l : ℕ} (J : Inserts F l)

include hu hb in
theorem ordered_tables (O : ℝ × ℝ)
    (pc : PredictableField F c) (hL : 0 ≤ L)
    (hbound : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ,
      0 ≤ c p.1 ω p.2 ∧ c p.1 ω p.2 ≤ L ∧ (p.2 ∉ U → c p.1 ω p.2 = 0))
    (hξ : Measurable[F 0] ξ) (hν : Measurable[F 0] ν)
    (hsupp : ∀ᵐ ω ∂P, ∀ i, I.time i ω ≤ (T : WithTop ℝ≥0) →
      ∀ᵐ x ∂(I.mass i ω).toMeasure, x ∈ (openInterval O).V)
    (hi : ∀ᵐ ω ∂P, (ξ ω).toMeasure ≤ (ν ω).toMeasure)
    (ho : OrderedImpulses P T I J)
    (h : IdentityPair O T) :
    ∃ w u W X, StableEvolution D (some O) T c w ξ (.inserted .empty I) W ∧
      StableEvolution D none T c u ν (.inserted .empty J) X ∧
      ∀ s ≤ T, Ordered P T (W s) (X s) w u :=
  inserted_order_of_bands D hu hb I J O pc hL hbound hξ hν hsupp hi ho
    (needs_of_pair D hu hb h ξ I) (positive_of_pair D hu hb h hν J)
    (positive_of_pair D hu hb h (initial_excess hξ hν hi).1 (residualInserts I J))

include hu hb in
theorem prior_and_post (O : ℝ × ℝ)
    (pc : PredictableField F c) (hL : 0 ≤ L)
    (hbound : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ,
      0 ≤ c p.1 ω p.2 ∧ c p.1 ω p.2 ≤ L ∧ (p.2 ∉ U → c p.1 ω p.2 = 0))
    (hξ : Measurable[F 0] ξ)
    (hsupp : ∀ᵐ ω ∂P, ∀ i, I.time i ω ≤ (T : WithTop ℝ≥0) →
      ∀ᵐ x ∂(I.mass i ω).toMeasure, x ∈ (openInterval O).V)
    (h : IdentityPair O T) :
    ∃ w u W X, StableEvolution D (some O) T c w ξ (.inserted .empty I) W ∧
      StableEvolution D none T c u ξ (.inserted .empty I) X ∧
      (∀ s ≤ T, Ordered P T (W s) (X s) w u) ∧
      ∀ s ≤ T, ∃ v z Y Z,
        StableEvolution D (some O) T c v ξ
          (.inserted .empty (strictPastInserts I (isStoppingTime_const F s))) Y ∧
        StableEvolution D none T c z ξ
          (.inserted .empty (strictPastInserts I (isStoppingTime_const F s))) Z ∧
        (∀ᵐ ω ∂P, ∀ᵐ p ∂box s univ,
          w p.1 ω p.2 = v p.1 ω p.2 ∧ u p.1 ω p.2 = z p.1 ω p.2) ∧
        (∀ᵐ ω ∂P, ∀ p : Point, D.N ω {p} ≠ 0 → p.1 ∈ Ioc 0 s →
          w p.1 ω p.2.1 = v p.1 ω p.2.1 ∧ u p.1 ω p.2.1 = z p.1 ω p.2.1) ∧
        W s =ᵐ[P] (fun ω => Y s ω + impulseAt I ω s) ∧
        X s =ᵐ[P] (fun ω => Z s ω + impulseAt I ω s) :=
  inserted_post_noise_of_prior D hu hb I O pc hL hbound hξ hsupp
    (needs_of_pair D hu hb h ξ I)
    (fun s _ => needs_of_pair D hu hb h ξ (strictPastInserts I (isStoppingTime_const F s)))

end Unified.Theory11.BandClosure
