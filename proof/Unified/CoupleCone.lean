import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! The almost-everywhere order on L¹ passes to weak limits of joint laws.
Only the real-valued distance detecting failure of the order is pushed forward,
so the source space need not be metrizable and the L¹ space need not be separable. -/

noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace Unified.Couple

variable {K S ι : Type*} [MeasurableSpace K] {ν : Measure K} {L : Filter ι}

/-- Order passes to two simultaneous L¹ limits, even if the exceptional set varies. -/
theorem cone_tendsto [L.NeBot] {f g : ι → Lp ℝ 1 ν} {u v : Lp ℝ 1 ν}
    (hf : Tendsto f L (𝓝 u)) (hg : Tendsto g L (𝓝 v))
    (h : ∀ᶠ i in L, ∀ᵐ y ∂ν, f i y ≤ g i y) :
    ∀ᵐ y ∂ν, u y ≤ v y :=
  (Lp.coeFn_le u v).mpr (le_of_tendsto_of_tendsto hf hg
    (h.mono fun _ hi => (Lp.coeFn_le _ _).mp hi))

variable [TopologicalSpace S] {f g : S → Lp ℝ 1 ν}

theorem cone_closed (hf : Continuous f) (hg : Continuous g) :
    IsClosed {x | ∀ᵐ y ∂ν, f x y ≤ g x y} := by
  have he : {x | ∀ᵐ y ∂ν, f x y ≤ g x y} = {x | f x ≤ g x} := by
    ext x
    exact Lp.coeFn_le _ _
  rw [he]
  exact isClosed_le hf hg

variable [MeasurableSpace S] [OpensMeasurableSpace S]

theorem cone_map_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → S}
    (hf : Continuous f) (hg : Continuous g) (hx : AEMeasurable X P) :
    (∀ᵐ x ∂P.map X, ∀ᵐ y ∂ν, f x y ≤ g x y) ↔
      ∀ᵐ ω ∂P, ∀ᵐ y ∂ν, f (X ω) y ≤ g (X ω) y :=
  ae_map_iff hx (cone_closed hf hg).measurableSet

variable {μ : ProbabilityMeasure S} {μs : ι → ProbabilityMeasure S}

/-- The probability of violating the order is lower semicontinuous under weak convergence. -/
theorem cone_liminf (hf : Continuous f) (hg : Continuous g)
    (ht : Tendsto μs L (𝓝 μ)) :
    (μ : Measure S) {x | ¬ ∀ᵐ y ∂ν, f x y ≤ g x y} ≤
      liminf (fun i => (μs i : Measure S) {x | ¬ ∀ᵐ y ∂ν, f x y ≤ g x y}) L := by
  let d : S → ℝ := fun x => dist (f x ⊔ g x) (g x)
  have hd : Continuous d := (hf.sup hg).dist hg
  have he (ρ : ProbabilityMeasure S) :
      (ρ.map d : Measure ℝ) ({0}ᶜ) =
        (ρ : Measure S) {x | ¬ ∀ᵐ y ∂ν, f x y ≤ g x y} := by
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hd.measurable
      (measurableSet_singleton _).compl]
    congr 1
    ext x
    change (¬ d x = 0) ↔ ¬ ∀ᵐ y ∂ν, f x y ≤ g x y
    exact not_congr ((dist_eq_zero.trans sup_eq_right).trans (Lp.coeFn_le _ _).symm)
  have hm := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous μs μ ht hd
  have hl := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hm
    (isClosed_singleton (x := (0 : ℝ))).isOpen_compl
  simpa only [he] using hl

theorem cone_limit [L.NeBot] (hf : Continuous f) (hg : Continuous g)
    (ht : Tendsto μs L (𝓝 μ))
    (h : ∀ᶠ i in L, ∀ᵐ x ∂(μs i : Measure S), ∀ᵐ y ∂ν, f x y ≤ g x y) :
    ∀ᵐ x ∂(μ : Measure S), ∀ᵐ y ∂ν, f x y ≤ g x y := by
  have hz : Tendsto (fun i => (μs i : Measure S) {x | ¬ ∀ᵐ y ∂ν, f x y ≤ g x y})
      L (𝓝 0) := tendsto_const_nhds.congr' (h.mono fun _ hi => (ae_iff.mp hi).symm)
  exact ae_iff.mpr (le_bot_iff.mp ((cone_liminf hf hg ht).trans_eq hz.liminf_eq))

/-- Sequential formulation for laws supported on the order relation. -/
theorem cone_weak_limit {μn : ℕ → ProbabilityMeasure S} (hf : Continuous f)
    (hg : Continuous g) (ht : Tendsto μn atTop (𝓝 μ))
    (h : ∀ n, ∀ᵐ x ∂(μn n : Measure S), ∀ᵐ y ∂ν, f x y ≤ g x y) :
    ∀ᵐ x ∂(μ : Measure S), ∀ᵐ y ∂ν, f x y ≤ g x y :=
  cone_limit hf hg ht (Eventually.of_forall h)

/-- One full-measure event for all countably many horizons. The measures on
the space-time domains and the onset of order may vary with the horizon. -/
theorem cone_limit_all [L.NeBot] {J : Type*} [Countable J] {A : J → Type*}
    [∀ j, MeasurableSpace (A j)] {ρ : ∀ j, Measure (A j)}
    {u v : ∀ j, S → Lp ℝ 1 (ρ j)} (hu : ∀ j, Continuous (u j))
    (hv : ∀ j, Continuous (v j)) (ht : Tendsto μs L (𝓝 μ))
    (h : ∀ j, ∀ᶠ i in L, ∀ᵐ x ∂(μs i : Measure S), ∀ᵐ y ∂ρ j, u j x y ≤ v j x y) :
    ∀ᵐ x ∂(μ : Measure S), ∀ j, ∀ᵐ y ∂ρ j, u j x y ≤ v j x y :=
  ae_all_iff.mpr fun j => cone_limit (hu j) (hv j) ht (h j)

end Unified.Couple
