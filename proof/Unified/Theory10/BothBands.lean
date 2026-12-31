import Unified.Theory10.FreeBands

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory10
open Unified.Stable Unified.Tail
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {M R : ℝ} (hm : 0 < M)
open SheTheorem Unified.Conv Unified.Couple.Lip
open scoped Unified.Conv
variable {u v c : ℝ≥0 → Ω → ℝ → ℝ} {τ : Ω → WithTop ℝ≥0}
variable {L : ℝ} (A : Heat) (hc : Multiplier F U c L) [F.IsComplete P] [F.IsRightContinuous]
    {G : Ω → ℝ × ℝ → ℝ}
variable {φ : ℝ → ℝ} {B : ℝ} {f : ℝ≥0 × ℝ → ℝ}
open Unified.Gaussian
open scoped BoundedContinuousFunction
variable {H : ℕ → ℝ≥0 → Ω → ℝ → ℝ}
    {X : ℕ → Ω → FiniteMeasure ℝ} {Y : Ω → FiniteMeasure ℝ}
    {K : (ℝ → ℝ) → ℝ≥0 × ℝ → ℝ} {Z : (ℝ → ℝ) → Ω → ℝ}
variable {ξ ν : Ω → FiniteMeasure ℝ} {n : ℕ} {I : Inserts F n} {q : Ω × ℝ≥0 × ℝ → ℝ}
variable {ε : ℕ → ℝ} {J : ℕ → ℝ≥0 → Ω → ℝ} {J₀ : ℝ≥0 → Ω → ℝ}
    {r : ℕ → Ω → ℝ} {r₀ z : Ω → ℝ}
variable {H' : ℕ → ℝ≥0 → Ω → ℝ → ℝ} {Z' : (ℝ → ℝ) → Ω → ℝ}
namespace Window
variable (V : Window) (W : Measure Traj) [IsProbabilityMeasure W]
    (bm : IsBrownianReal (fun (t : ℝ≥0) (w : Traj) => w t) W)

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem free_positive (ho : V.RawOrder D W S U ε M c H H' Z Z') :
    RawPositive D S U ε M c H' (heatTest S) Z' :=
  fun s hs n hn => (ho s hs n hn).mono fun _ hw => hw.1.trans hw.2

include hu hb hm hc in
/-- Arbitrary positive upper cap. The scalar readings are enough for
both domains, without assuming an upper measure or a solution equation. -/
theorem both_cap (hS : S ≤ T) (hh : FieldLimit F P T H u)
    (hf : FieldLimit F P T H' v) (hε : ∀ n, 0 < ε n) (he : Tendsto ε atTop (𝓝 0))
    (hz : KnownRead P F S Z) (hz' : KnownRead P F S Z') (hout : Z (oneSet V.Vᶜ) = 0)
    (ho : V.RawOrder D W S U ε M c H H' Z Z') :
    ∃ Y N : Ω → FiniteMeasure ℝ, Measurable[F S] Y ∧ Measurable[F S] N ∧
      CapState D S U M c u (V.test W S) Z Y ∧ CapState D S U M c v (heatTest S) Z' N ∧
      ∀ᵐ ω ∂P, (Y ω).toMeasure ≤ (N ω).toMeasure ∧ ∀ᵐ x ∂(Y ω).toMeasure, x ∈ V.V := by
  obtain ⟨N,hn,hν⟩ := free_cap D hu hb hm hc hS hf hz' hε he (V.free_positive D W ho)
  have hr := V.ring_from_fields D hu hb hm hc W hS hh hf hε he hν ho
  have hp : RingPositive D S U M c u (V.test W S) Z := by
    intro s hs
    obtain ⟨J,R,hj,ha⟩ := hr s hs
    exact ⟨J,R,hj,ha.mono fun _ h => h.1⟩
  obtain ⟨Y,hy,ha⟩ := positive_state D hu hb hm hc hh.target
    (hh.finite.mono fun _ h => h.mono_measure (box_mono hS _)) (V.regular W S) hz hp
  refine ⟨Y,N,hy,hn,ha,hν,Eventually.and (ae_measure_order ?_) (V.cap_support D W hout ha)⟩
  intro d
  have ht := union_mem_ring d
  obtain ⟨_,_,hj,hle⟩ := hr _ ht
  obtain ⟨_,hi⟩ := ha _ (one_test (ring_meas ht))
  filter_upwards [version_eq D hi hj,hle] with ω he hl
  exact he.le.trans hl.2

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem positive_bands (ho : V.BandData D W T S U c H H' Z Z') :
    PositiveBands D T S U c H' Z' := by
  intro i
  obtain ⟨ε,h,h',hp,he,_,hf,hr⟩ := ho i
  exact ⟨ε,h',hp,he,hf,V.free_positive D W hr⟩

include hc in
/-- The free terminal measures are constructed first from the right
side of the finite-band inequalities. The same measures then dominate
the killed ones, for each cap and after cap removal. -/
theorem both_density (hS : S ≤ T) (hξ : Measurable[F 0] ξ) (hq : Density F P T q)
    (hx : ∀ i : ℕ, Capped D (V.pathDensity W bm).heat T U (i+1 : ℝ) c (H i)
      (V.initial W ξ + V.source W q))
    (hf : ∀ i : ℕ, Capped D freeHeat T U (i+1 : ℝ) c (H' i) (startFlow ξ + sourceFlow q))
    (ho : V.BandData D W T S U c H H' (densityStart S (V.test W S) ξ q)
      (densityStart S (heatTest S) ξ q)) :
    ∃ N : ℕ → Ω → FiniteMeasure ℝ,
      CapFormulas D S U c H' N (heatTest S) (densityStart S (heatTest S) ξ q) ∧
      Realized D hu hb freeHeat T S c H' N (startFlow ξ + sourceFlow q) (heatTest S)
        (densityStart S (heatTest S) ξ q) ∧
      V.Recovered D hu hb W (V.pathDensity W bm).heat T S c H N
        (V.initial W ξ + V.source W q) (densityStart S (V.test W S) ξ q) := by
  obtain ⟨N,_,hν⟩ := free_caps D hu hb hc hS (known_density (regular_heat S) hS hξ hq)
    (V.positive_bands D W ho)
  exact ⟨N,hν,Unified.Theory10.density_state D hu hb hc hS hξ hq hf hν,
    V.density_from_bands D hu hb hc W bm hS hξ hq hx hν ho⟩

include hc in
/-- The field uses the strict prior input. Both terminal readings use
insertStart, so masses inserted at S contribute directly. -/
theorem both_inserted (hS : S ≤ T) (hξ : Measurable[F 0] ξ)
    (hx : ∀ i : ℕ, Capped D (V.pathDensity W bm).heat T U (i+1 : ℝ) c (H i)
      (beforeInput I (V.initial W ξ) (V.impulse W)))
    (hf : ∀ i : ℕ, Capped D freeHeat T U (i+1 : ℝ) c (H' i)
      (beforeInput I (startFlow ξ) impulseFlow))
    (ho : V.BandData D W T S U c H H' (insertStart S (V.test W S) ξ I)
      (insertStart S (heatTest S) ξ I)) :
    ∃ N : ℕ → Ω → FiniteMeasure ℝ,
      CapFormulas D S U c H' N (heatTest S) (insertStart S (heatTest S) ξ I) ∧
      Realized D hu hb freeHeat T S c H' N (beforeInput I (startFlow ξ) impulseFlow)
        (heatTest S) (insertStart S (heatTest S) ξ I) ∧
      V.Recovered D hu hb W (V.pathDensity W bm).heat T S c H N
        (beforeInput I (V.initial W ξ) (V.impulse W)) (insertStart S (V.test W S) ξ I) := by
  obtain ⟨N,_,hν⟩ := free_caps D hu hb hc hS (known_insert (regular_heat S) I S hξ)
    (V.positive_bands D W ho)
  exact ⟨N,hν,Unified.Theory10.inserted_state D hu hb hc hS hξ hf hν,
    V.inserted_from_bands D hu hb hc W bm hS hξ hx hν ho⟩

end Window
end Unified.Theory10
