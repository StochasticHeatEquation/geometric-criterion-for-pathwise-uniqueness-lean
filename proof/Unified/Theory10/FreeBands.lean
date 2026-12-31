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

/-- No reference measure or second domain is required. -/
def RawPositive (S : ℝ≥0) (U : Set ℝ) (ε : ℕ → ℝ) (M : ℝ) (c : ℝ≥0 → Ω → ℝ → ℝ)
    (H : ℕ → ℝ≥0 → Ω → ℝ → ℝ) (K : (ℝ → ℝ) → ℝ≥0 × ℝ → ℝ)
    (Z : (ℝ → ℝ) → Ω → ℝ) : Prop :=
  ∀ s ∈ ringSets, ∀ n, ε n ≤ M → ∀ᵐ ω ∂P,
    0 ≤ rawRead D S U (ε n) M (K (oneSet s)) c (H n) (Z (oneSet s)) ω

include hu hb hm hc in
theorem positive_limit (hS : S ≤ T) (hh : FieldLimit F P T H u)
    (hk : RegularKernel K) (hε : ∀ n, 0 < ε n) (he : Tendsto ε atTop (𝓝 0))
    (ho : RawPositive D S U ε M c H K Z) : RingPositive D S U M c u K Z := by
  intro s hs
  have hf := hk.meas (one_test (ring_meas hs)).1
  have hB := hk.bound (one_bound s)
  obtain ⟨J,R,hj⟩ := Window.endpoint_exists D hu hm hc hS hh hf hB (Z (oneSet s))
  refine ⟨J,R,hj,?_⟩
  obtain ⟨k,ht,hl⟩ := (raw_limit D hu hb hm hc hS hh hf hB hε he hj).exists_seq_tendsto_ae
  have hn : ∀ᵐ ω ∂P, ∀ n, ε n ≤ M →
      0 ≤ rawRead D S U (ε n) M (K (oneSet s)) c (H n) (Z (oneSet s)) ω := by
    apply ae_all_iff.mpr
    intro n
    by_cases h : ε n ≤ M
    · exact (ho s hs n h).mono fun _ hw _ => hw
    exact ae_of_all _ fun _ h' => (h h').elim
  filter_upwards [hl,hn] with ω hw hv
  exact ge_of_tendsto hw (((he.comp ht.tendsto_atTop).eventually (gt_mem_nhds hm)).mono
    fun n h => hv (k n) h.le)

include hu hb hm hc in
theorem free_cap (hS : S ≤ T) (hh : FieldLimit F P T H u)
    (hz : KnownRead P F S Z) (hε : ∀ n, 0 < ε n) (he : Tendsto ε atTop (𝓝 0))
    (ho : RawPositive D S U ε M c H (heatTest S) Z) :
    ∃ Y : Ω → FiniteMeasure ℝ, Measurable[F S] Y ∧ CapState D S U M c u (heatTest S) Z Y :=
  positive_state D hu hb hm hc hh.target
    (hh.finite.mono fun _ h => h.mono_measure (box_mono hS _)) (regular_heat S) hz
    (positive_limit D hu hb hm hc hS hh (regular_heat S) hε he ho)

def PositiveBands (T S : ℝ≥0) (U : Set ℝ) (c : ℝ≥0 → Ω → ℝ → ℝ)
    (H : ℕ → ℝ≥0 → Ω → ℝ → ℝ) (Z : (ℝ → ℝ) → Ω → ℝ) : Prop :=
  ∀ i : ℕ, ∃ ε : ℕ → ℝ, ∃ h : ℕ → ℝ≥0 → Ω → ℝ → ℝ,
    (∀ n, 0 < ε n) ∧ Tendsto ε atTop (𝓝 0) ∧ FieldLimit F P T h (H i) ∧
    RawPositive D S U ε (i+1 : ℝ) c h (heatTest S) Z

include hu hb hc in
theorem free_caps (hS : S ≤ T) (hz : KnownRead P F S Z)
    (ho : PositiveBands D T S U c H Z) :
    ∃ N : ℕ → Ω → FiniteMeasure ℝ, (∀ i, Measurable[F S] (N i)) ∧
      CapFormulas D S U c H N (heatTest S) Z := by
  have ex (i : ℕ) : ∃ Y : Ω → FiniteMeasure ℝ, Measurable[F S] Y ∧
      CapState D S U (i+1 : ℝ) c (H i) (heatTest S) Z Y := by
    obtain ⟨ε,h,hp,he,hh,hr⟩ := ho i
    exact free_cap D hu hb (by positivity) hc hS hh hz hp he hr
  choose N hm hn using ex
  exact ⟨N,hm,fun φ hf B hB i => hn i φ ⟨hf,B,hB⟩⟩

end Unified.Theory10
