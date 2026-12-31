import Unified.Theory09.StableResidual
import Unified.Theory09.Fubini

open MeasureTheory Filter Set SheTheorem ProbabilityTheory
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory09

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {W : WhiteNoise P F}
    {ι : Stable.Index} {D : Stable.MarkedPRM ι P F}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    {a α γ : ℝ} {f : ℝ → ℝ} [F.IsRightContinuous] [F.IsComplete P]

/-- Linear generator identity with drift evaluated at the left state. -/
def linearIdentity (P : Measure Ω) (μ : FiniteMeasure ℝ) (X : Paths.Process Ω)
    (σ : Ω → WithTop ℝ≥0) (t : ℝ≥0) (f : ℝ → ℝ) : Prop :=
  let Y := fun ω => Gaussian.pair (X (endTime σ t ω) ω) f
  Integrable Y P ∧ (∫ ω, Y ω ∂P) - Gaussian.pair μ f =
    (1/2:ℝ) * ∫ p, Gaussian.pair (preState X p) (deriv (deriv f)) ∂stopped P σ

theorem linear_of_centered (H : Paths.PathData P F α μ X u) (ha : 0 < a)
    (j : ℝ) (n : ℕ) (T t : ℝ≥0) (hf : Gaussian.IsTest f) :
    let σ := shapeStop X u a j n T t
    Integrable (stoppedProcess (residual μ X f) σ t) P →
    (∫ ω, stoppedProcess (residual μ X f) σ t ω ∂P) = 0 →
    linearIdentity P μ X σ t f := by
  intro σ hi hz
  obtain ⟨hA,he⟩ := stopped_drift H ha j n T t hf
  let A := fun ω => ∫ s in Ioc (0:ℝ) (endTime σ t ω : ℝ), Gaussian.drift X f ω s
  let M := stoppedProcess (residual μ X f) σ t
  have eq : (fun ω => Gaussian.pair (X (endTime σ t ω) ω) f) =
      fun ω => M ω + (1/2:ℝ) * A ω + Gaussian.pair μ f := by
    funext ω
    unfold M stoppedProcess residual A endTime
    ring
  unfold linearIdentity
  rw [eq]
  have h₁ : Integrable (fun ω => (1/2:ℝ) * A ω) P := hA.const_mul _
  have h₂ : Integrable (fun ω => M ω + (1/2:ℝ) * A ω) P := hi.add h₁
  refine ⟨h₂.add (integrable_const _),?_⟩
  change (∫ ω, M ω + (1/2:ℝ) * A ω + Gaussian.pair μ f ∂P) - _ = _
  have hM : Integrable M P := hi
  change (∫ ω, M ω ∂P) = 0 at hz
  change (∫ ω, A ω ∂P) = _ at he
  rw [integral_add h₂ (integrable_const (Gaussian.pair μ f)),integral_add hM h₁,
    integral_const_mul,integral_const,probReal_univ,one_smul,hz,he]
  ring

theorem stable_linear (S : Stable.Solution D γ μ X u) (ha : 0 < a)
    (n : ℕ) (T t : ℝ≥0) (hf : Gaussian.IsTest f) :
    linearIdentity P μ X (shapeStop X u a (ι.val*γ) n T t) t f := by
  obtain ⟨hi,he⟩ := stable_centered S ha n T t hf
  exact linear_of_centered S.paths ha _ n T t hf hi he

theorem gaussian_linear (S : Gaussian.Solution W γ μ X u) (ha : 0 < a)
    (n : ℕ) (T t : ℝ≥0) (hf : Gaussian.IsTest f) :
    linearIdentity P μ X (shapeStop X u a (2*γ) n T t) t f := by
  obtain ⟨hi,he⟩ := test_centered S ha n T t hf
  exact linear_of_centered S.paths ha _ n T t hf (hi.integrable one_le_two) he

end Unified.Theory09
