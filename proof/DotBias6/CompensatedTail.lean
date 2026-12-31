import DotBias6.Marked
import DotBias6.TailTest
import DotBias6.FieldCap
import Unified.TailJump

open MeasureTheory ProbabilityTheory Set Filter Topology
open Unified Unified.Stable Unified.Local16
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace DotBias6

variable {Ω E ι : Type*} [m : MeasurableSpace Ω] [NormedAddCommGroup E]
  {F : Filtration ℝ≥0 m} {a : Index} {P Q : Measure Ω}
  {r v T : ℝ≥0} {σ : Ω → WithTop ℝ≥0} {A B : ℝ≥0∞}

/-- Event formulation of the required conditional maximal inequality. -/
def CompensatedTail (Q : Measure Ω) (F : Filtration ℝ≥0 m)
    (α : ℝ) (C B A : ℝ≥0∞) (r v : ℝ≥0) (I : ℝ≥0 → Ω → E) : Prop :=
  ∀ l : ℝ, 0 < l → ∀ G : Set Ω, MeasurableSet[F r] G →
    Q (G ∩ {ω | ∃ t ∈ Icc r v, l < ‖I t ω‖}) ≤
      C * (ENNReal.ofReal l ^ (-α) * B +
        ENNReal.ofReal l ^ (-(α-1)) * B ^ ((α-1)/α) * A ^ (1/α)) * Q G

def biasTailConstant (a : Index) : ℝ≥0∞ :=
  25600 * max 1 (Unified.BridgeScale.C a)

theorem biasTailConstant_finite (a : Index) : biasTailConstant a < ∞ :=
  ENNReal.mul_lt_top (by norm_num) (max_lt ENNReal.one_lt_top (Unified.BridgeScale.C_lt_top a))

def stopVector (σ : Ω → WithTop ℝ≥0) (H : ℝ≥0 → Ω → ℝ → E)
    (t : ℝ≥0) (ω : Ω) (y : ℝ) : E :=
  if 0 < t ∧ (t:WithTop ℝ≥0) ≤ σ ω then H t ω y else 0

variable [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [Countable ι]
  [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]

/-- The field H can already include a predictable original-law cap.
The marked integral uses the original D and its original compensation. -/
def MarkedTailGoal (D : MarkedPRM a P F) (Q : Measure Ω)
    (R : Ω → ℝ≥0 → ℝ → ℝ) (T : ℝ≥0) (b : HilbertBasis ι ℝ E) : Prop :=
  ∀ {r v : ℝ≥0}, r ≤ v → v ≤ T →
    ∀ {σ : Ω → WithTop ℝ≥0}, IsStoppingTime F σ →
      (∀ ω, ↑r ≤ σ ω) → (∀ ω, σ ω ≤ ↑v) →
    ∀ {H : ℝ≥0 → Ω → ℝ → E}, Tail.Pred F H →
    ∀ {S : Set Point}, MeasurableSet S → ∀ {I : ℝ≥0 → Ω → E},
      Tail.Jump b D (stopVector σ H) r v S I →
    ∀ {B A : ℝ≥0∞}, B ≠ ∞ → A ≠ ∞ →
      (∀ᵐ ω ∂Q, Tail.clock a.val r v (stopVector σ H) ω ≤ B) →
      (∀ᵐ ω ∂Q, amplitudeClock a R r (σ ω).untopA ω ≤ A) →
      CompensatedTail Q F a.val (biasTailConstant a) B A r v I

#print CompensatedTail
#print MarkedTailGoal
#print axioms biasTailConstant_finite
end DotBias6
