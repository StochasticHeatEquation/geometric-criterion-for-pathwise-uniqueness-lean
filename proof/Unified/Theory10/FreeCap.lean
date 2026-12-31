import Unified.Theory10.FreeRead
import Unified.Theory10.BandSource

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

/-- Only ring indicators must be supplied. The input versions need not
be chosen simultaneously, or even be measurable before modification. -/
def RingPositive (S : ℝ≥0) (U : Set ℝ) (M : ℝ) (c u : ℝ≥0 → Ω → ℝ → ℝ)
    (K : (ℝ → ℝ) → ℝ≥0 × ℝ → ℝ) (Z : (ℝ → ℝ) → Ω → ℝ) : Prop :=
  ∀ s ∈ ringSets, ∃ J R, PairAt D U S M (K (oneSet s)) c u (Z (oneSet s)) J R ∧
    ∀ᵐ ω ∂P, 0 ≤ R ω

include hu hb hm hc in
theorem positive_state (hp : PredictableField F u) (hs : Square P S univ u)
    (hk : RegularKernel K) (hz : KnownRead P F S Z) (ho : RingPositive D S U M c u K Z) :
    ∃ Y : Ω → FiniteMeasure ℝ, Measurable[F S] Y ∧ CapState D S U M c u K Z Y := by
  obtain ⟨J,R,hr,hl⟩ := square_law D hu hb hm hc hp hs hk hz
  have hn (s : Set ℝ) (ht : s ∈ ringSets) : ∀ᵐ ω ∂P, 0 ≤ R (oneSet s) ω := by
    obtain ⟨_,_,hj,he⟩ := ho s ht
    filter_upwards [version_eq D (hr _ (one_test (ring_meas ht))).2 hj,he] with ω hw hv
    rw [hw]
    exact hv
  obtain ⟨Y,hy,_,he⟩ := represent_read (F := F) (S := S) hl
    (fun _ ht => (hr _ (one_test (ring_meas ht))).1) hn
  exact ⟨Y,hy,fun φ hf => ⟨J φ,(hr _ hf).2.1,(he φ hf).trans (hr _ hf).2.2⟩⟩

omit [F.IsRightContinuous] in
/-- The original versions of all ring readings and the total mass are
identified on one event. General bounded tests are identified separately. -/
theorem cap_matches {r : (ℝ → ℝ) → Ω → ℝ}
    (hy : CapState D S U M c u K Z Y)
    (hr : ∀ φ, BTest φ → ∃ J, PairAt D U S M (K φ) c u (Z φ) J (r φ)) :
    (∀ᵐ ω ∂P, (Y ω).toMeasure univ = ENNReal.ofReal (r 1 ω) ∧
      ∀ s ∈ ringSets, evaluate Y (oneSet s) ω = r (oneSet s) ω) ∧
    ∀ φ, BTest φ → evaluate Y φ =ᵐ[P] r φ := by
  have he (φ : ℝ → ℝ) (hf : BTest φ) : evaluate Y φ =ᵐ[P] r φ :=
    version_eq D (hy φ hf).choose_spec (hr φ hf).choose_spec
  refine ⟨?_,he⟩
  filter_upwards [(ae_ball_iff ring_count).mpr
    (fun _ hs => he _ (one_test (ring_meas hs)))] with ω hw
  have h : evaluate Y (oneSet univ) ω = r 1 ω := by
    simpa [oneSet] using hw univ ring_alg.univ_mem
  refine ⟨?_,hw⟩
  rw [← h]
  simp only [evaluate,pair,oneSet,integral_indicator_one MeasurableSet.univ,Measure.real,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

end Unified.Theory10
