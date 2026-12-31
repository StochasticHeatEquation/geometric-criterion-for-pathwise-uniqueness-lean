import Unified.Theory10.FreeCap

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

variable {r' : (ℝ → ℝ) → Ω → ℝ}

omit [IsProbabilityMeasure P] in
/-- All increasing ring exhaustions, in particular the compact-core
exhaustions of core_cover, work on the *same* event. The order of
quantifiers follows from the measure representation already obtained. -/
theorem sample_limits (h : ∀ s ∈ ringSets, evaluate Y (oneSet s) =ᵐ[P] r' (oneSet s)) :
    ∀ᵐ ω ∂P, ∀ s ∈ ringSets, (Y ω).toMeasure.real s = r' (oneSet s) ω ∧
      ∀ k : ℕ → Set ℝ, (∀ n, k n ∈ ringSets) → Monotone k → ⋃ n, k n = s →
        Tendsto (fun n => r' (oneSet (k n)) ω) atTop (𝓝 (r' (oneSet s) ω)) := by
  filter_upwards [(ae_ball_iff ring_count).mpr h] with ω hw
  have he (s : Set ℝ) (hs : s ∈ ringSets) : (Y ω).toMeasure.real s = r' (oneSet s) ω := by
    simpa only [evaluate,pair,oneSet,integral_indicator_one (ring_meas hs)] using hw s hs
  intro s hs
  refine ⟨he s hs,?_⟩
  intro k hk ha hu
  have ht := tendsto_measure_iUnion_atTop (μ := (Y ω).toMeasure) ha
  rw [hu] at ht
  rw [← he s hs]
  exact ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ht).congr'
    (Eventually.of_forall fun n => he _ (hk n))

include hu hb hm hc in
/-- Direct form for given free-line readings. The same sample measure
also represents each prescribed bounded measurable test almost surely. -/
theorem sample_state (hp : PredictableField F u) (hs : Square P S univ u)
    (hz : KnownRead P F S Z)
    (hr : ∀ φ, BTest φ → ∃ J, PairAt D U S M (heatTest S φ) c u (Z φ) J (r' φ))
    (ho : ∀ s ∈ ringSets, ∀ᵐ ω ∂P, 0 ≤ r' (oneSet s) ω) :
    ∃ Y : Ω → FiniteMeasure ℝ, Measurable[F S] Y ∧
      CapState D S U M c u (heatTest S) Z Y ∧
      (∀ᵐ ω ∂P, (Y ω).toMeasure univ = ENNReal.ofReal (r' 1 ω) ∧
        ∀ s ∈ ringSets, (Y ω).toMeasure.real s = r' (oneSet s) ω ∧
          ∀ k : ℕ → Set ℝ, (∀ n, k n ∈ ringSets) → Monotone k → ⋃ n, k n = s →
            Tendsto (fun n => r' (oneSet (k n)) ω) atTop (𝓝 (r' (oneSet s) ω))) ∧
      ∀ φ, BTest φ → evaluate Y φ =ᵐ[P] r' φ := by
  have h : RingPositive D S U M c u (heatTest S) Z := by
    intro s ht
    obtain ⟨J,hj⟩ := hr _ (one_test (ring_meas ht))
    exact ⟨J,_,hj,ho s ht⟩
  obtain ⟨Y,hy,ha⟩ := positive_state D hu hb hm hc hp hs (regular_heat S) hz h
  obtain ⟨he,hg⟩ := cap_matches D ha hr
  exact ⟨Y,hy,ha,(he.mono fun _ hw => hw.1).and
    (sample_limits (Y := Y) (r' := r') (fun _ ht => hg _ (one_test (ring_meas ht)))),hg⟩

end Unified.Theory10
