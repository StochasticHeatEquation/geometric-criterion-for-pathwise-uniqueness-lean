import Unified.Local16.NoiseClock
import Unified.Local16.ShortChange

/-! Identifying the law in the weak equation with the terminal law in
the noise bound. There is no choice of a second density or driving noise. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Stable.Laplace
open Unified.BridgeScale Unified.Tail Unified.Clock Unified.Gaussian
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16.Control.JumpTilt

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P] {c : Control a} {l : ℝ}
  {D : MarkedPRM a P F} {u : Paths.Field Ω} {X : Paths.Process Ω} {μ : FiniteMeasure ℝ}
  {I Z : ℝ≥0 → Ω → ℝ} {Q : ℝ≥0 → Measure Ω}

theorem canonical (j : JumpTilt c D μ X u l I Z Q)
    (h : LocalSolution D c.γ μ X u) :
    let hu := h.paths.predictable
    let hb := fun p => (j.small p).1
    (∀ᵐ ω ∂P, ∀ t, I t ω = c.logIntegral D j.cutoff hu hb t ω ∧
      Z t ω = c.likelihood D j.cutoff hu hb t ω) ∧ Q = c.law D j.cutoff hu hb := by
  intro hu hb
  have hi := j.kernel.unique (c.logIntegral_spec D j.cutoff hu hb)
  have he : ∀ᵐ ω ∂P, ∀ t, I t ω = c.logIntegral D j.cutoff hu hb t ω ∧
      Z t ω = c.likelihood D j.cutoff hu hb t ω := by
    filter_upwards [hi] with ω hw t
    exact ⟨hw t,by rw [j.likelihood,c.likelihood_eq D j.cutoff hu hb,hw t]⟩
  refine ⟨he,?_⟩
  funext t
  rw [j.density,law]
  apply withDensity_congr_ae
  filter_upwards [he] with ω hw
  rw [(hw t).2]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {H : Ω → ℝ≥0 → ℝ → E}

theorem noise (j : JumpTilt c D μ X u l I Z Q) (hs : LocalSolution D c.γ μ X u)
    (h : Measurable[F.predictable.prod (borel ℝ)]
      (fun p : (ℝ≥0 × Ω) × ℝ => H p.1.2 p.1.1 p.2)) (T : ℝ≥0)
    (hi : ∀ᵐ ω ∂P, noiseClock a H T ω < ∞) :
    let Y := fun n => Vector.compensated a D.N (fun z => 1+c.field l u z)
      (Vector.thin a (marked H) n)
    let A := noiseClock a H T
    let B := 15 * max 1 (C a)
    ∃ L : ℝ≥0 → Ω → E, Adapted F L ∧ (∀ ω, IsCadlag (fun t => L t ω)) ∧
      (∀ r : ℝ, 0 < r →
        Tendsto (fun n => Q T {ω | ∃ t ≤ T, r < ‖Y n t ω - L t ω‖}) atTop (𝓝 0) ∧
        Q T {ω | ∃ t ≤ T, r < ‖L t ω‖} ≤ B * ∫⁻ ω, min 1 (A ω / ENNReal.ofReal (r^a.val)) ∂Q T) ∧
      ∀ q : ℝ, 1 ≤ q → q < a.val →
        (∫⁻ ω, (peak (size L) T ω)^q ∂Q T) ≤
          ENNReal.ofReal (stableConst B.toReal a.val q) * ∫⁻ ω, (A ω)^(q/a.val) ∂Q T := by
  have hi' := (j.equivalent T _).mpr hi
  rw [(j.canonical hs).2] at hi' ⊢
  exact c.tilted_noise_clock D j.cutoff hs.paths.predictable (fun p => (j.small p).1) h T hi'

end Unified.Local16.Control.JumpTilt
