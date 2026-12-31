import Unified.Theory10.RegularSource
import Unified.ConvStableLinear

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

def noiseTest (S : ℝ≥0) (U : Set ℝ) (M : ℝ) (c u : ℝ≥0 → Ω → ℝ → ℝ)
    (f : ℝ≥0 × ℝ → ℝ) :=
  markPart S U (Ioc 0 M) (scalarRead (backward c f) u)

omit m [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem regular_noise (h : RegularKernel K) (S : ℝ≥0) (U : Set ℝ) (M : ℝ)
    (c u : ℝ≥0 → Ω → ℝ → ℝ) (z : Ω × Point) :
    RegularRead (fun φ => noiseTest S U M c u (K φ) z) := by
  by_cases hz : z.2 ∈ Ioc 0 S ×ˢ U ×ˢ Ioc 0 M
  · simp only [noiseTest,markPart,indicator_of_mem hz,scalarRead,backward,smul_eq_mul]
    exact ((h.row _).times _).times _
  simp only [noiseTest,markPart,indicator_of_notMem hz]
  exact zero_regular

omit m [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem noise_bound (h : ∀ p, ‖f p‖ ≤ B) (S : ℝ≥0) (U : Set ℝ) (M : ℝ)
    (c u : ℝ≥0 → Ω → ℝ → ℝ) (z : Ω × Point) :
    |noiseTest S U M c u f z| ≤ |noiseTest S U M c u (fun _ => B) z| := by
  by_cases hz : z.2 ∈ Ioc 0 S ×ˢ U ×ˢ Ioc 0 M
  · simp only [noiseTest,markPart,indicator_of_mem hz,scalarRead,backward,smul_eq_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((h _).trans (le_abs_self B)) (by positivity)) (abs_nonneg _)
  simp only [noiseTest,markPart,indicator_of_notMem hz,le_refl]

def ScalarFamily (S : ℝ≥0) (U : Set ℝ) (M : ℝ) (c u : ℝ≥0 → Ω → ℝ → ℝ)
    (K : (ℝ → ℝ) → ℝ≥0 × ℝ → ℝ) (Z : (ℝ → ℝ) → Ω → ℝ)
    (J : (ℝ → ℝ) → ℝ≥0 → Ω → ℝ) (R : (ℝ → ℝ) → Ω → ℝ) : Prop :=
  ∀ φ, BTest φ → Measurable[F S] (R φ) ∧
    PairAt D U S M (K φ) c u (Z φ) (J φ) (R φ)

include hu hb hc in
theorem scalar_family (hx : Capped D A S U M c u G) (h : RegularKernel K)
    (hz : KnownRead P F S Z) : ∃ J R, ScalarFamily D S U M c u K Z J R := by
  classical
  have ex (φ : ℝ → ℝ) : ∃ J R, BTest φ → Measurable[F S] R ∧
      PairAt D U S M (K φ) c u (Z φ) J R := by
    by_cases hf : BTest φ
    · obtain ⟨B,hB⟩ := hf.2
      obtain ⟨J,R,_,hr⟩ := build_pair D hu hb A hc le_rfl hx (h.meas hf.1)
        (h.bound hB) (hz.1 φ hf)
      exact ⟨J,R,fun _ => hr⟩
    exact ⟨0,0,fun h' => (hf h').elim⟩
  choose J R he using ex
  exact ⟨J,R,he⟩

variable {J : (ℝ → ℝ) → ℝ≥0 → Ω → ℝ} {R₀ : (ℝ → ℝ) → Ω → ℝ}
    {fs : ℕ → ℝ → ℝ} {ψ : ℝ → ℝ}

include hu hb hc in
/-- The constant backward test supplies a local cost bound. No moment of
the random spatial L² norm is used. -/
theorem noise_limit (hx : Capped D A S U M c u G) (h : RegularKernel K)
    (hr : ScalarFamily D S U M c u K Z J R₀) (hf : BP fs φ B) :
    TendstoInMeasure P (fun n => J (fs n) S) atTop (J φ S) := by
  obtain ⟨I,_,_,_,hi,_⟩ := build_pair D hu hb A hc le_rfl hx (f := fun _ => B)
    measurable_const (fun _ => le_rfl) (Z := fun _ => 0) measurable_const
  exact Compensated.dominated
    (fun n => (hr _ ⟨hf.meas n,B,hf.bound n⟩).2.1)
    (hr φ ⟨hf.target,B,hf.upper⟩).2.1 hi.localCost
    (fun n => noise_bound (h.bound (hf.bound n)) S U M c u)
    (fun z => (regular_noise h S U M c u z).limit hf) S

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem scalar_eq (hr : ScalarFamily D S U M c u K Z J R₀) (hf : BTest φ) :
    ∀ᵐ ω ∂P, R₀ φ ω = adjusted a S U M c u K Z φ ω + J φ S ω := by
  filter_upwards [(hr _ hf).2.2] with ω e
  unfold adjusted
  rw [e]
  ring

theorem BTest.sum {g k : ℝ → ℝ} (hf : BTest g) (hg : BTest k) : BTest (g + k) := by
  obtain ⟨hm,B,hb⟩ := hf
  obtain ⟨hn,C,hh⟩ := hg
  exact ⟨hm.add hn,B+C,fun x => (norm_add_le _ _).trans (add_le_add (hb x) (hh x))⟩

theorem BTest.mul {g : ℝ → ℝ} (hf : BTest g) (b : ℝ) : BTest (fun x => b * g x) := by
  obtain ⟨hm,B,hb⟩ := hf
  exact ⟨measurable_const.mul hm,‖b‖ * B,fun x => by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _)⟩

end Unified.Theory10
