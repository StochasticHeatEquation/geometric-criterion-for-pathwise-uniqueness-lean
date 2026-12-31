import Unified.Theory10.ScalarClosure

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

/-- Only scalar inequalities at the fixed endpoint, separately on each
member of the countable algebra. No killed measure or positive field is assumed. -/
def RingOrder (S : ℝ≥0) (U : Set ℝ) (M : ℝ) (c u : ℝ≥0 → Ω → ℝ → ℝ)
    (K : (ℝ → ℝ) → ℝ≥0 × ℝ → ℝ) (Z : (ℝ → ℝ) → Ω → ℝ)
    (ν : Ω → FiniteMeasure ℝ) : Prop :=
  ∀ s ∈ ringSets, ∃ J R, PairAt D U S M (K (oneSet s)) c u (Z (oneSet s)) J R ∧
    ∀ᵐ ω ∂P, 0 ≤ R ω ∧ R ω ≤ evaluate ν (oneSet s) ω

def CapState (S : ℝ≥0) (U : Set ℝ) (M : ℝ) (c u : ℝ≥0 → Ω → ℝ → ℝ)
    (K : (ℝ → ℝ) → ℝ≥0 × ℝ → ℝ) (Z : (ℝ → ℝ) → Ω → ℝ)
    (Y : Ω → FiniteMeasure ℝ) : Prop :=
  ∀ φ, BTest φ → ∃ J, PairAt D U S M (K φ) c u (Z φ) J (evaluate Y φ)

omit [F.IsRightContinuous] in
theorem version_eq {J J' : ℝ≥0 → Ω → ℝ} {r r' z : Ω → ℝ}
    (h : PairAt D U S M f c u z J r) (h' : PairAt D U S M f c u z J' r') :
    r =ᵐ[P] r' := by
  filter_upwards [h.1.unique h'.1,h.2,h'.2] with ω hw e e'
  rw [e,e',hw S]

omit [F.IsRightContinuous] in
theorem cap_state_unique {Y' : Ω → FiniteMeasure ℝ}
    (h : CapState D S U M c u K Z Y) (h' : CapState D S U M c u K Z Y') :
    Y =ᵐ[P] Y' := by
  apply probe_agreement
  intro j
  have hf : BTest (Unified.Resolve.probe j) :=
    ⟨(Unified.Resolve.probe j).continuous.measurable,_,(Unified.Resolve.probe j).norm_coe_le_norm⟩
  obtain ⟨_,h1⟩ := h _ hf
  obtain ⟨_,h2⟩ := h' _ hf
  exact version_eq D h1 h2

include hu hb hc in
theorem identify_cap (hS : S ≤ T) (hx : Capped D A T U M c u G)
    (h : RegularKernel K) (hz : KnownRead P F S Z)
    (ho : RingOrder D S U M c u K Z ν) :
    ∃ Y : Ω → FiniteMeasure ℝ, Measurable[F S] Y ∧
      (∀ᵐ ω ∂P, (Y ω).toMeasure ≤ (ν ω).toMeasure) ∧ CapState D S U M c u K Z Y := by
  have hs := restrict_cap D A hx hS
  obtain ⟨J,r,hr⟩ := scalar_family D hu hb A hc hs h hz
  have hl := scalar_law D hu hb A hc hs h hz hr
  have hd : RingData P ν (fun s => r (oneSet s)) := by
    constructor
    · intro s hs
      obtain ⟨_,_,hp,he⟩ := ho _ hs
      have eq := version_eq D (hr _ (one_test (ring_meas hs))).2 hp
      filter_upwards [eq,he] with ω hw e
      rw [hw]
      exact e
    intro s hs t ht hst
    dsimp only
    rw [one_union hst]
    exact hl.add (one_test (ring_meas hs)) (one_test (ring_meas ht))
  obtain ⟨Y,hm,hle,he⟩ := ring_extension
    (fun s hs' => (hr _ (one_test (ring_meas hs'))).1) hd
  refine ⟨Y,hm,hle,?_⟩
  intro φ hf
  exact ⟨J φ,(hr _ hf).2.1,(hl.agreement he hf).trans (hr _ hf).2.2⟩

variable {N : ℕ → Ω → FiniteMeasure ℝ}

include hu hb hc in
theorem identify_caps (hS : S ≤ T) (hx : ∀ i : ℕ, Capped D A T U (i+1 : ℝ) c (H i) G)
    (h : RegularKernel K) (hz : KnownRead P F S Z)
    (ho : ∀ i : ℕ, RingOrder D S U (i+1 : ℝ) c (H i) K Z (N i)) :
    ∃ X : ℕ → Ω → FiniteMeasure ℝ, (∀ i, Measurable[F S] (X i)) ∧
      (∀ᵐ ω ∂P, ∀ i, (X i ω).toMeasure ≤ (N i ω).toMeasure) ∧ CapFormulas D S U c H X K Z := by
  choose X hm he hp using fun i => identify_cap D hu hb A hc hS (hx i) h hz (ho i)
  exact ⟨X,hm,ae_all_iff.mpr he,fun φ hf B hB i => hp i φ ⟨hf,B,hB⟩⟩

end Unified.Theory10
