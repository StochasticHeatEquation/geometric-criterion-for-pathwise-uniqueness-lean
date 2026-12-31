import Unified.DotTakeover.NG.Four
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal
namespace Unified.NG
open Theory09
open _root_.Theory05.Walsh.Grid

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {W : WhiteNoise P F}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    {a γ : ℝ} {f g : ℝ → ℝ} {σ : Ω → WithTop ℝ≥0}
    [F.IsRightContinuous] [F.IsComplete P]

/- The scalar local-martingale rule still applies, simultaneously,
to the actual stopped noise after the finite variation is subtracted. -/
theorem scalar_projection (S : Gaussian.Solution W γ μ X u) (ha : 0 < a)
    (n : ℕ) (T t : ℝ≥0) (hf : Gaussian.IsTest f) (r : ℝ≥0) (d : ℕ)
    (φ : Fin d → _root_.Theory05.Walsh.RealTest) :
    let σ := shapeStop X u a (2*γ) n T t
    let M := noise μ X σ f
    let q := bracket u γ σ f
    ∃ τ : ℕ → Ω → WithTop ℝ≥0, IsLocalizingSequence F τ P ∧
      ∀ j i, Martingale (stoppedProcess (_root_.Theory05.Walsh.cap ((φ i).correct M q) r) (τ j)) F P := by
  obtain ⟨C,h⟩ := bounded S ha n T t hf
  exact real_ito _ _ h.x0 h.q0 (fun v => (h.hx.1 v).measurable) h.meas
    (h.paths.mono fun _ hp => hp.1) (h.paths.mono fun _ hp => ⟨hp.2.2.1,hp.2.1⟩)
    (Locally.of_prop h.hx) (Locally.of_prop h.hs) r d φ

/- On one cell the old product rule and the physical covariance agree,
including the finite-variation correction and the initial product. -/
theorem product_projection (S : Gaussian.Solution W γ μ X u) (ha : 0 < a)
    (n : ℕ) (T t : ℝ≥0) (hf : Gaussian.IsTest f) (hg : Gaussian.IsTest g) :
    let σ := shapeStop X u a (2*γ) n T t
    (∫ ω, readAt X σ f t ω * readAt X σ g t ω ∂P) -
      Gaussian.pair μ f * Gaussian.pair μ g =
    ((∫ ω, driftCell X σ f g 0 t ω ∂P) + (∫ ω, driftCell X σ g f 0 t ω ∂P) -
      (∫ ω, correction X σ f g 0 t ω ∂P)) +
        2 * ∫ p, cov u γ f g p ∂(stopped P σ).prod volume := by
  intro σ
  have e := (product_step S ha n T t hf hg (NNReal.coe_nonneg t)).2.2.2
  rw [initial_gap S.paths] at e
  rw [e]
  unfold productGap
  rw [Real.toNNReal_coe,physical_cross S ha n T t hf hg]
  unfold cov σ
  ring

#print axioms scalar_projection
#print axioms product_projection
end Unified.NG
