import Unified.BiasedShift.Stop

noncomputable section
open MeasureTheory Set Filter Topology SheTheorem ProbabilityTheory
open scoped NNReal ENNReal Topology Unified.Theory15.AfterCut RealInnerProductSpace
open SHEClosed.Conditional (Scheme)
namespace Unified.BiasedShift
open Unified.Local16 ClockRoot Window05
open Unified.Theory15.AfterCut SHEG14.SharpWeighted

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {F : Filtration ℝ≥0 mΩ}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] {α : ℝ}

def tailBudget (α l B A : ℝ) := l^(-α)*B + l^(-p α)*B^(p α/α)*A^(1/α)

theorem tailBudget_nonneg {α l B A : ℝ} (hl : 0 < l) (hB : 0 ≤ B) (hA : 0 ≤ A) :
    0 ≤ tailBudget α l B A := by unfold tailBudget; positivity

def SupportStopped {E : Type*} [Zero E] (r : ℝ≥0) (σ : Ω → ℝ≥0) (H : ℝ≥0 → Ω → ℝ → E) :=
  ∀ t ω y, t ∉ Ioc r (σ ω) → H t ω y = 0

/-- Exact remaining prerequisite: the L28 size-biased conditional tail on
the original driver with deterministic α-clock caps. Both fields are
specializations of that original statement, not new assumptions about paths. -/
structure CompensatedTail (d : Driver P F α) (Q : Measure Ω)
    (R : ℝ≥0 → Ω → ℝ → ℝ) (C : ℝ) : Prop where
  scalar : ∀ (r T : ℝ≥0) (σ : Ω → ℝ≥0) (H : ℝ≥0 → Ω → ℝ → ℝ) (I : ℝ≥0 → Ω → ℝ)
    (B A l : ℝ), r < T → T ≤ 2 →
    IsStoppingTime F (fun ω => (σ ω : WithTop ℝ≥0)) →
    (∀ ω, r ≤ σ ω ∧ σ ω ≤ T) → Unified.Tail.Pred F H →
    SupportStopped r σ H → Window05.Integral d H I → (∀ᵐ ω ∂Q, I r ω = 0) →
    0 ≤ B → 0 ≤ A → 0 < l →
    (∀ᵐ ω ∂Q, Unified.Tail.clock α r T H ω ≤ ENNReal.ofReal B) →
    (∀ᵐ ω ∂Q, Unified.Tail.clock α r (σ ω) R ω ≤ ENNReal.ofReal A) →
    ∀ G : Set Ω, MeasurableSet[F r] G →
      Q (G ∩ {ω | ∃ t ∈ Icc r T, l < |I t ω|}) ≤ ENNReal.ofReal (C*tailBudget α l B A)*Q G
  hilbert : ∀ (r s δ : ℝ≥0) (σ : Ω → ℝ≥0) (G : ℝ≥0 → Ω → ℝ → E 0 δ)
    (N : ℝ≥0 → Ω → E 0 δ) (B A l : ℝ),
    r < time r s δ → time r s δ ≤ 2 →
    IsStoppingTime F (fun ω => (σ ω : WithTop ℝ≥0)) →
    (∀ ω, r ≤ σ ω ∧ σ ω ≤ time r s δ) → Unified.Tail.Pred F (restoreH r s δ α G) →
    SupportStopped r σ (restoreH r s δ α G) → PulledHilbert d r s δ G N →
    0 ≤ B → 0 ≤ A → 0 < l →
    (∀ᵐ ω ∂Q, Unified.Tail.clock α r (time r s δ) (restoreH r s δ α G) ω ≤ ENNReal.ofReal B) →
    (∀ᵐ ω ∂Q, Unified.Tail.clock α r (σ ω) R ω ≤ ENNReal.ofReal A) →
    ∀ S : Set Ω, MeasurableSet[F r] S →
      Q (S ∩ {ω | ∃ t ∈ Icc r (time r s δ), l < ‖N t ω‖}) ≤ ENNReal.ofReal (C*tailBudget α l B A)*Q S

theorem restoreV_support {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    {r s δ : ℝ≥0} (hs : 0 < s) {τ : Ω → ℝ≥0} {G : ℝ≥0 → Ω → ℝ → E'}
    (hG : ∀ t ω y, ¬ (0 < t ∧ t ≤ τ ω) → G t ω y = 0) :
    SupportStopped r (fun ω => time r s (τ ω)) (restoreV r s δ α G) := by
  intro t ω y ht
  unfold restoreV
  split
  · rename_i hdom
    obtain ⟨v,rfl⟩ := covered hs hdom.1.le
    have hno : ¬ (0 < v ∧ v ≤ τ ω) := by
      intro h
      exact ht ⟨hdom.1, (time_strict r hs).monotone h.2⟩
    rw [time,add_tsub_cancel_left,mul_div_cancel_left₀ _ hs.ne',hG _ _ _ hno,smul_zero]
  · rfl

def tailFactor (α : ℝ) := 1+(normC^α)+(normC^α)^(p α/α)

theorem tailBudget_combined {α γ l B A : ℝ} (h : Range α γ)
    (hl : 0 < l) (hB : 0 ≤ B) (hA : 0 ≤ A) :
    tailBudget α l B A + tailBudget α l (normC^α*B) A ≤ tailFactor α*tailBudget α l B A := by
  have hM : 0 ≤ normC^α := Real.rpow_nonneg normC_pos.le _
  unfold tailBudget tailFactor
  rw [Real.mul_rpow hM hB]
  have h1 : 0 ≤ l^(-α)*B := by positivity
  have h2 : 0 ≤ l^(-p α)*B^(p α/α)*A^(1/α) := by positivity
  have h3 : 0 ≤ normC^α * (l^(-p α)*B^(p α/α)*A^(1/α)) := by positivity
  have h4 : 0 ≤ (normC^α)^(p α/α) * (l^(-α)*B) := by positivity
  linarith only [h3,h4]

end Unified.BiasedShift
