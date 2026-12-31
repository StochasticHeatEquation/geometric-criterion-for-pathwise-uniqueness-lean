import Unified.Theory10.RegularNoise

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
variable {J : (ℝ → ℝ) → ℝ≥0 → Ω → ℝ} {R₀ : (ℝ → ℝ) → Ω → ℝ}
    {fs : ℕ → ℝ → ℝ} {ψ : ℝ → ℝ}

structure ReadLaw (P : Measure Ω) (r : (ℝ → ℝ) → Ω → ℝ) : Prop where
  add : ∀ {φ ψ}, BTest φ → BTest ψ → r (φ + ψ) =ᵐ[P] r φ + r ψ
  mul : ∀ {φ}, BTest φ → ∀ b : ℝ, r (fun x => b * φ x) =ᵐ[P] fun ω => b * r φ ω
  limit : ∀ {f g B}, BP f g B → ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ ω ∂P,
    Tendsto (fun n => r (f (k n)) ω) atTop (𝓝 (r g ω))

include hb hc in
theorem scalar_law_base (hp : PredictableField F u) (hs : Square P S univ u)
    (h : RegularKernel K) (hz : KnownRead P F S Z) (hr : ScalarFamily D S U M c u K Z J R₀)
    (hl : ∀ {f : ℕ → ℝ → ℝ} {g B}, BP f g B →
      TendstoInMeasure P (fun n => J (f n) S) atTop (J g S)) :
    ReadLaw P R₀ := by
  have hd := adjusted_regular hb hc h hz hp hs a M
  constructor
  · intro φ ψ hf hg
    have hi := (hr _ hf).2.1.add (hr _ hg).2.1
    have he : noiseTest S U M c u (K φ) + noiseTest S U M c u (K ψ) =
        noiseTest S U M c u (K (φ + ψ)) :=
      funext fun z => ((regular_noise h S U M c u z).add hf hg).symm
    unfold noiseTest at he
    rw [he] at hi
    filter_upwards [hd,scalar_eq D hr hf,scalar_eq D hr hg,scalar_eq D hr (hf.sum hg),
      (hr _ (hf.sum hg)).2.1.unique hi] with ω hw h1 h2 h3 h4
    simp only [Pi.add_apply] at h4 ⊢
    rw [h3,h1,h2,hw.add hf hg,h4 S]
    ring
  · intro φ hf b
    have hi := (hr _ hf).2.1.mul b
    have he : (fun z => b * noiseTest S U M c u (K φ) z) =
        noiseTest S U M c u (K (fun x => b * φ x)) :=
      funext fun z => ((regular_noise h S U M c u z).mul hf b).symm
    unfold noiseTest at he
    rw [he] at hi
    filter_upwards [hd,scalar_eq D hr hf,scalar_eq D hr (hf.mul b),
      (hr _ (hf.mul b)).2.1.unique hi] with ω hw h1 h2 h3
    rw [h2,h1,hw.mul hf b,h3 S,mul_add]
  intro f g B hf
  obtain ⟨k,hk,he⟩ := (hl hf).exists_seq_tendsto_ae
  refine ⟨k,hk,?_⟩
  have hall (n : ℕ) := scalar_eq D hr (φ := f n) ⟨hf.meas n,B,hf.bound n⟩
  filter_upwards [hd,he,ae_all_iff.mpr hall,scalar_eq D hr (φ := g) ⟨hf.target,B,hf.upper⟩]
    with ω hw hl ha hg
  rw [hg]
  exact (((hw.limit hf).comp hk.tendsto_atTop).add hl).congr'
    (Eventually.of_forall fun n => (ha (k n)).symm)

include hu hb hc in
theorem scalar_law (hx : Capped D A S U M c u G) (h : RegularKernel K)
    (hz : KnownRead P F S Z) (hr : ScalarFamily D S U M c u K Z J R₀) :
    ReadLaw P R₀ :=
  scalar_law_base D hb hc hx.1 hx.2.1 h hz hr (fun hf => noise_limit D hu hb A hc hx h hr hf)

omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem ReadLaw.agreement (h : ReadLaw P R₀)
    (hr : ∀ s ∈ ringSets, evaluate Y (oneSet s) =ᵐ[P] R₀ (oneSet s)) (hf : BTest φ) :
    evaluate Y φ =ᵐ[P] R₀ φ := by
  have he (ω : Ω) : RegularRead (fun φ => evaluate Y φ ω) :=
    regular_integral (Y ω).toMeasure
  suffices ClosedReads (fun φ => evaluate Y φ =ᵐ[P] R₀ φ) from this.all hf
  refine ⟨hr,?_,?_,?_⟩
  · intro f g h1 h2 e1 e2
    filter_upwards [h.add h1 h2,e1,e2] with ω hw ha hb
    rw [(he ω).add h1 h2,hw,Pi.add_apply,ha,hb]
  · intro f h1 e1 b
    filter_upwards [h.mul h1 b,e1] with ω hw ha
    rw [(he ω).mul h1 b,hw,ha]
  intro f g B h1 e1
  obtain ⟨k,hk,hl⟩ := h.limit h1
  filter_upwards [hl,ae_all_iff.mpr e1] with ω hw ha
  exact tendsto_nhds_unique (((he ω).limit h1).comp hk.tendsto_atTop)
    (hw.congr' (Eventually.of_forall fun n => (ha (k n)).symm))

end Unified.Theory10
