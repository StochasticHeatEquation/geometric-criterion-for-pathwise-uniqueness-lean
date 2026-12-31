import L43.Positive
import L43.Orig

/-! Conditional downstream comparison for different tables and starts.
The two finite-band order inputs remain explicit. Domination is tested
on the aggregate mass at the union of times, including a missing batch. -/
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

variable {n : ℕ} (I : Inserts F n) {ξ : Ω → FiniteMeasure ℝ}
    (K : ℝ × ℝ → ℝ → ℝ) (hk : Measurable (Function.uncurry K))
    (ha : ∀ T s y, ⇑(A.atom T s y) =ᵐ[volume] Theory10.Window.slab K T (s,y))
    (V : Theory10.Window)
variable [F.IsComplete P] [F.IsRightContinuous]
    {ν : Ω → FiniteMeasure ℝ} {l : ℕ} (J : Inserts F l)

def NeedsPrior (D : MarkedPRM a P F) (O : ℝ × ℝ) (T : ℝ≥0) (U : Set ℝ)
    (c : ScalarField Ω) (L : ℝ) (ξ : Ω → FiniteMeasure ℝ) (I : Inserts F n) :=
  ∀ d, Multiplier F U d L → (∀ s ω y, 0 ≤ d s ω y) →
    SameCoefficient P T U c U d → PriorComparison D (openInterval O) T U d ξ I

def NeedsPositive (D : MarkedPRM a P F) (T : ℝ≥0) (U : Set ℝ)
    (c : ScalarField Ω) (L : ℝ) (ξ : Ω → FiniteMeasure ℝ) (I : Inserts F n) :=
  ∀ d, Multiplier F U d L → (∀ s ω y, 0 ≤ d s ω y) →
    SameCoefficient P T U c U d → FreePrior D T U d ξ I

include hu hb in
theorem inserted_order_of_bands (O : ℝ × ℝ)
    (pc : PredictableField F c) (hL : 0 ≤ L)
    (hbound : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ,
      0 ≤ c p.1 ω p.2 ∧ c p.1 ω p.2 ≤ L ∧ (p.2 ∉ U → c p.1 ω p.2 = 0))
    (hξ : Measurable[F 0] ξ) (hν : Measurable[F 0] ν)
    (hsupp : ∀ᵐ ω ∂P, ∀ i, I.time i ω ≤ (T : WithTop ℝ≥0) →
      ∀ᵐ x ∂(I.mass i ω).toMeasure, x ∈ (openInterval O).V)
    (hi : ∀ᵐ ω ∂P, (ξ ω).toMeasure ≤ (ν ω).toMeasure)
    (ho : OrderedImpulses P T I J)
    (hp : NeedsPrior D O T U c L ξ I)
    (hf : NeedsPositive D T U c L ν J)
    (hr : NeedsPositive D T U c L (fun ω => measure_excess (ξ ω) (ν ω)) (residualInserts I J)) :
    ∃ w u W X, StableEvolution D (some O) T c w ξ (.inserted .empty I) W ∧
      StableEvolution D none T c u ν (.inserted .empty J) X ∧
      ∀ s ≤ T, Ordered P T (W s) (X s) w u := by
  obtain ⟨w,u,W,X,hw,hx,hord⟩ := inserted_pair_of_prior D hu hb I O pc hL hbound hξ hsupp hp
  obtain ⟨z,N,hn⟩ := free_evolution_of_prior D hu hb J pc hL hbound hν hf
  obtain ⟨v,Y,hy⟩ := free_evolution_of_prior D hu hb (residualInserts I J) pc hL hbound
    (initial_excess hξ hν hi).1 hr
  exact ⟨w,z,W,N,hw,hn,stable_order_larger_inserts D hu hb pc hL hbound hi ho hord hx hy hn⟩

include hu hb in
theorem inserted_post_noise_of_prior (O : ℝ × ℝ)
    (pc : PredictableField F c) (hL : 0 ≤ L)
    (hbound : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ,
      0 ≤ c p.1 ω p.2 ∧ c p.1 ω p.2 ≤ L ∧ (p.2 ∉ U → c p.1 ω p.2 = 0))
    (hξ : Measurable[F 0] ξ)
    (hsupp : ∀ᵐ ω ∂P, ∀ i, I.time i ω ≤ (T : WithTop ℝ≥0) →
      ∀ᵐ x ∂(I.mass i ω).toMeasure, x ∈ (openInterval O).V)
    (hp : NeedsPrior D O T U c L ξ I)
    (hr : ∀ s ≤ T, NeedsPrior D O T U c L ξ (strictPastInserts I (isStoppingTime_const F s))) :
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
        X s =ᵐ[P] (fun ω => Z s ω + impulseAt I ω s) := by
  obtain ⟨w,u,W,X,hw,hx,hord⟩ := inserted_pair_of_prior D hu hb I O pc hL hbound hξ hsupp hp
  refine ⟨w,u,W,X,hw,hx,hord,?_⟩
  intro s hs
  let hτ := isStoppingTime_const F s
  obtain ⟨v,z,Y,Z,hy,hz,_⟩ := inserted_pair_of_prior D hu hb (strictPastInserts I hτ)
    O pc hL hbound hξ (strict_past_support I hτ hsupp) (hr s hs)
  obtain ⟨he,hm⟩ := stable_post_insert D hs (A := some O) I hsupp hw hy
  obtain ⟨he',hm'⟩ := stable_post_insert D hs (A := none) I
    (ae_of_all _ fun _ _ _ => ae_of_all _ fun _ => mem_univ _) hx hz
  refine ⟨v,z,Y,Z,hy,hz,?_,?_,hm,hm'⟩
  · filter_upwards [he,he'] with ω h1 h2 using h1.and h2
  · filter_upwards [predictable_equal_at_atoms D hw.2.1.1 hy.2.1.1 he,
      predictable_equal_at_atoms D hx.2.1.1 hz.2.1.1 he'] with ω h1 h2 p h3 h4
    exact ⟨h1 p h3 h4,h2 p h3 h4⟩

end Unified.Theory11.BandClosure

#print axioms Unified.Theory11.BandClosure.inserted_order_of_bands
#print axioms Unified.Theory11.BandClosure.inserted_post_noise_of_prior
