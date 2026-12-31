import Unified.CoupleCone
import Unified.CoupleOrder

/-! Recover pathwise order of finite measures from weak convergence of
joint laws with continuous L¹ density coordinates on finite horizons. -/

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Couple

/-- Natural time horizons suffice for an a.e. assertion on positive time
and then a.e. space. No measurability of the predicate is needed. -/
theorem ae_positive_of_horizons {p : ℝ × ℝ → Prop}
    (h : ∀ n : ℕ, ∀ᵐ z ∂Clock.spaceTime n, p z) :
    ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), ∀ᵐ y ∂volume, p (s, y) := by
  have he : Ioi (0 : ℝ) = ⋃ n : ℕ, Ioc (0 : ℝ) ((n : ℝ≥0) : ℝ) := by
    ext s
    rw [mem_iUnion]
    constructor
    · intro hs
      obtain ⟨n, hn⟩ := exists_nat_ge s
      exact ⟨n, hs, by simpa using hn⟩
    · rintro ⟨n, hn⟩
      exact hn.1
  rw [he, ae_restrict_iUnion_iff]
  exact fun n => Measure.ae_ae_of_ae_prod (h n)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Paths.Process Ω} {u v : Paths.Field Ω}

/-- Space-time order needs no value of either density at any particular time. -/
theorem order_of_horizons (hx : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    (hy : ∀ᵐ ω ∂P, IsCadlag (fun t => Y t ω))
    (hu : Paths.RepresentsLeft P X u) (hv : Paths.RepresentsLeft P Y v)
    (h : ∀ n : ℕ, ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime n,
      u p.1.toNNReal ω p.2 ≤ v p.1.toNNReal ω p.2) :
    ∀ᵐ ω ∂P, ∀ t, (X t ω : Measure ℝ) ≤ (Y t ω : Measure ℝ) := by
  apply order_of_density hx hy hu hv
  filter_upwards [ae_all_iff.mpr h] with ω hω
  exact ae_positive_of_horizons
    (p := fun z => u z.1.toNNReal ω z.2 ≤ v z.1.toNNReal ω z.2) hω

variable {S : Type*}

/-- The L¹ coordinates of the realized joint law represent the original
predictable density, modulo the space-time null sets on each horizon. -/
def DensityCoordinates (P : Measure Ω) (R : Ω → S)
    (f : ∀ n : ℕ, S → Lp ℝ 1 (Clock.spaceTime n)) (u : Paths.Field Ω) : Prop :=
  ∀ n : ℕ, ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime n,
    f n (R ω) p = (u p.1.toNNReal ω p.2 : ℝ)

variable [TopologicalSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]
    {R : Ω → S} {f g : ∀ n : ℕ, S → Lp ℝ 1 (Clock.spaceTime n)}
    {ι : Type*} {L : Filter ι} [L.NeBot]
    {μ : ProbabilityMeasure S} {μs : ι → ProbabilityMeasure S}

/-- Recover the original measure inequality simultaneously at all times.
For each horizon the approximations need only eventually be ordered. -/
theorem recover_order (hx : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    (hy : ∀ᵐ ω ∂P, IsCadlag (fun t => Y t ω))
    (hu : Paths.RepresentsLeft P X u) (hv : Paths.RepresentsLeft P Y v)
    (hR : AEMeasurable R P) (hμ : P.map R = (μ : Measure S))
    (hf : ∀ n, Continuous (f n)) (hg : ∀ n, Continuous (g n))
    (hu' : DensityCoordinates P R f u) (hv' : DensityCoordinates P R g v)
    (ht : Tendsto μs L (𝓝 μ))
    (h : ∀ n, ∀ᶠ i in L, ∀ᵐ x ∂(μs i : Measure S),
      ∀ᵐ p ∂Clock.spaceTime n, f n x p ≤ g n x p) :
    ∀ᵐ ω ∂P, ∀ t, (X t ω : Measure ℝ) ≤ (Y t ω : Measure ℝ) := by
  apply order_of_horizons hx hy hu hv
  intro n
  have hl := cone_limit (hf n) (hg n) ht (h n)
  rw [← hμ] at hl
  filter_upwards [(cone_map_iff (hf n) (hg n) hR).mp hl, hu' n, hv' n] with ω hω h₁ h₂
  filter_upwards [hω,h₁,h₂] with p hp h₁p h₂p
  rw [h₁p, h₂p] at hp
  exact hp

/-- Sequential form with the limiting law specified directly as a pushforward. -/
theorem recover_sequence_order {Q : ProbabilityMeasure Ω} {laws : ℕ → ProbabilityMeasure S}
    (hx : ∀ᵐ ω ∂(Q : Measure Ω), IsCadlag (fun t => X t ω))
    (hy : ∀ᵐ ω ∂(Q : Measure Ω), IsCadlag (fun t => Y t ω))
    (hu : Paths.RepresentsLeft (Q : Measure Ω) X u)
    (hv : Paths.RepresentsLeft (Q : Measure Ω) Y v)
    (hR : Measurable R)
    (hf : ∀ n, Continuous (f n)) (hg : ∀ n, Continuous (g n))
    (hu' : DensityCoordinates (Q : Measure Ω) R f u)
    (hv' : DensityCoordinates (Q : Measure Ω) R g v)
    (ht : Tendsto laws atTop (𝓝 (Q.map R)))
    (h : ∀ i n, ∀ᵐ x ∂(laws i : Measure S),
      ∀ᵐ p ∂Clock.spaceTime n, f n x p ≤ g n x p) :
    ∀ᵐ ω ∂(Q : Measure Ω), ∀ t, (X t ω : Measure ℝ) ≤ (Y t ω : Measure ℝ) :=
  recover_order hx hy hu hv hR.aemeasurable (ProbabilityMeasure.toMeasure_map Q).symm
    hf hg hu' hv' ht (fun n => Eventually.of_forall fun i => h i n)

/-- One common full-measure event for all specified pairs of a countable family.
The index relation can encode the desired initial-measure comparisons. -/
theorem recover_order_family {J : Type*} [Countable J] (rel : J → J → Prop)
    {Z : J → Paths.Process Ω} {w : J → Paths.Field Ω}
    {c : J → ∀ n : ℕ, S → Lp ℝ 1 (Clock.spaceTime n)}
    (hz : ∀ j, ∀ᵐ ω ∂P, IsCadlag (fun t => Z j t ω))
    (hw : ∀ j, Paths.RepresentsLeft P (Z j) (w j))
    (hR : AEMeasurable R P) (hμ : P.map R = (μ : Measure S))
    (hc : ∀ j n, Continuous (c j n))
    (hd : ∀ j, DensityCoordinates P R (c j) (w j))
    (ht : Tendsto μs L (𝓝 μ))
    (h : ∀ j k, rel j k → ∀ n, ∀ᶠ i in L, ∀ᵐ x ∂(μs i : Measure S),
      ∀ᵐ p ∂Clock.spaceTime n, c j n x p ≤ c k n x p) :
    ∀ᵐ ω ∂P, ∀ j k, rel j k → ∀ t, (Z j t ω : Measure ℝ) ≤ (Z k t ω : Measure ℝ) := by
  refine ae_all_iff.mpr fun j => ae_all_iff.mpr fun k => ?_
  by_cases hjk : rel j k
  · exact (recover_order (hz j) (hz k) (hw j) (hw k) hR hμ
      (hc j) (hc k) (hd j) (hd k) ht (h j k hjk)).mono fun _ hω _ => hω
  · exact Eventually.of_forall fun _ h' => (hjk h').elim

end Unified.Couple
