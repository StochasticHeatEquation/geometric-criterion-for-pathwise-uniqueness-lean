import SHEUnified.ChainLimits
import SHEUnified.WindowCorrelation

open MeasureTheory ProbabilityTheory Filter Set Unified.Theory14
open scoped ENNReal NNReal
namespace SHEUnified

variable {M Ω : Type} [MeasurableSpace M] [StandardBorelSpace M] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {η : Measure M} [SigmaFinite η]
    {d : ℕ} {v l : ℝ} {A : Ω → Set (ℝ × M)}

/-- The same finite-intensity approximation works for every pair of
tests. A window need not catch every input point. Once it catches every
point accepted on this sample, its terminal state is already exact. -/
theorem chain_window_exhaustion (hv : 0 < v) (hl : 0 < l)
    (I : Dual.Input P ((volume.restrict (Ioc 0 v)).prod η) A)
    (S : Scheme d (ℝ × M)) (f : State d) (F : ℝ → ℝ → State d →o State d)
    (flow : FlowOn v F) (hcalc : MeasurableConstruction S f F v)
    (V U : Ω → ℝ → State d)
    (he : ∀ᵐ ω ∂P, Interlaces S f v Prod.fst F (A ω) (V ω) (U ω))
    (hf : ∀ᵐ ω ∂P, (acceptedSet S v Prod.fst (A ω) (U ω)).Finite) :
    ∃ Z : ℕ → Ω → State d, (∀ n, Measurable (Z n)) ∧
      (∀ n, ∀ x y : State d, 0 ≤ covariance (fun ω => test l x (Z n ω))
        (fun ω => test l y (Z n ω)) P) ∧
      ∀ᵐ ω ∂P, ∀ᶠ n in atTop, V ω v = Z n ω := by
  choose Z hm hc hz using fun n : ℕ =>
    finite_window_correlation S f F hv hl I flow hcalc
      (measurableSet_spanningSets η n) (measure_spanningSets_lt_top η n).ne
  refine ⟨Z,hm,hc,?_⟩
  filter_upwards [he,hf,poisson_time_simple I,ae_all_iff.mpr hz] with ω h fin hs hw
  filter_upwards [eventual_cover η fin] with n hn
  obtain ⟨X,T,hx,ht,eq⟩ := hw n
  exact (same_after_window hv hs h fin inter_subset_right
    (fun _ hp => ⟨hn hp,hp.1⟩) hx ht).trans eq.symm

/-- Poisson chain correlation for arbitrary probability spaces and
standard Borel marks of sigma-finite intensity. The chain only needs
finitely many *accepted* points up to the observation time. The construction
is measurable on ordered finite input lists. The measure of the whole
input region, and the chain's moments, may both be infinite. -/
theorem general_poisson_chain_correlation (hv : 0 < v) (hl : 0 < l)
    (I : Dual.Input P ((volume.restrict (Ioc 0 v)).prod η) A)
    (S : Scheme d (ℝ × M)) (f : State d) (F : ℝ → ℝ → State d →o State d)
    (flow : FlowOn v F) (hcalc : MeasurableConstruction S f F v)
    (V U : Ω → ℝ → State d)
    (he : ∀ᵐ ω ∂P, Interlaces S f v Prod.fst F (A ω) (V ω) (U ω))
    (hf : ∀ᵐ ω ∂P, (acceptedSet S v Prod.fst (A ω) (U ω)).Finite)
    (x y : State d) :
    0 ≤ covariance (fun ω => test l x (V ω v)) (fun ω => test l y (V ω v)) P := by
  obtain ⟨Z,hm,hc,hs⟩ := chain_window_exhaustion hv hl I S f F flow hcalc V U he hf
  exact (covariance_of_eventual_equality hl hm hs x y (fun n => hc n x y)).2

end SHEUnified
