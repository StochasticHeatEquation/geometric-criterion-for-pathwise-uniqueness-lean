import SHEUnified.PoissonCorrelation

open MeasureTheory ProbabilityTheory Set Unified.Theory14
open scoped NNReal ENNReal

namespace SHEUnified

/-- The observation space can be completed. Only the input record needs
a standard Borel space. The dynamics are specified under its pushforward law. -/
theorem recorded_poisson_correlation {M Z : Type} [MeasurableSpace M] [StandardBorelSpace M]
    [MeasurableSpace Z] [StandardBorelSpace Z]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {R : Ω → Z} (hR : Measurable R)
    {η : Measure M} [SigmaFinite η] {v l : ℝ} (hv : 0 < v) (hl : 0 < l)
    {A : Z → Set (ℝ × M)}
    (I : Dual.Input (P.map R) ((volume.restrict (Ioc 0 v)).prod η) A)
    {d : ℕ} (S : Scheme d (ℝ × M)) (f : State d) (F : ℝ → ℝ → State d →o State d)
    (V U : Z → ℝ → State d) (hm : Measurable fun z => V z v)
    (he : ∀ᵐ z ∂P.map R, Interlaces S f v Prod.fst F (A z) (V z) (U z))
    (hf : ∀ᵐ z ∂P.map R, (acceptedSet S v Prod.fst (A z) (U z)).Finite)
    {Y : Ω → State d} (hY : ∀ᵐ ω ∂P, Y ω = V (R ω) v)
    (x y : State d) :
    0 ≤ covariance (fun ω => test l x (Y ω)) (fun ω => test l y (Y ω)) P := by
  letI : IsProbabilityMeasure (P.map R) :=
    ⟨by rw [Measure.map_apply hR MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have h := poisson_chain_correlation hv hl I S f F V U hm he hf x y
  have hx : Measurable (fun z => test l x (V z v)) := (measurable_test l x).comp hm
  have hy : Measurable (fun z => test l y (V z v)) := (measurable_test l y).comp hm
  have h' : 0 ≤ covariance (fun ω => test l x (V (R ω) v))
      (fun ω => test l y (V (R ω) v)) P :=
    h.trans_eq (covariance_map_fun hx.aestronglyMeasurable hy.aestronglyMeasurable hR.aemeasurable)
  have hm' (w : State d) : (∫ ω, test l w (Y ω) ∂P) = ∫ ω, test l w (V (R ω) v) ∂P :=
    integral_congr_ae (hY.mono fun _ hω => congrArg (test l w) hω)
  unfold covariance at h' ⊢
  rw [hm' x, hm' y]
  refine h'.trans_eq (integral_congr_ae ?_)
  filter_upwards [hY] with ω hω
  rw [hω]

end SHEUnified
