import Unified.Laplace30.UniformShort
import Unified.Laplace30.AllLoss
import Unified.Laplace30.Marginal

/-! What remains of the full two-start short bound is exactly the
multiplicative lower bound for the chosen pair. There is no order,
weak-limit, truncation or tightness input in this reduction. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open Unified.Local16 Unified.Local17.Physical
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Laplace30

universe u
set_option maxHeartbeats 1400000

theorem short_laplace_reduced {α γ : ℝ} (ha : 1 < α ∧ α ≤ 2)
    (hg : 1/α ≤ γ ∧ γ < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (T : ℝ≥0), 0 < T →
      ∀ (S : Set (ℝ → ℝ)) (L : ℝ), (∀ f ∈ S, Test f L) → UniformDecay S →
      ∀ ε : ℝ, 0 < ε → ∃ ξ₀ R : ℝ, 0 < ξ₀ ∧ 0 < R ∧
      ∀ r : Regularization α, r.ξ ≤ ξ₀ → Icc (-R) R ⊆ r.D →
      ∀ P : Terminal, SchemeTerminal.{u} r γ T P →
      ∀ f ∈ S, ∀ μ ν : State,
        0 ≤ delta P f μ ν ∧
        (value P f μ * value P f ν ≤ value P f (μ+ν) →
          delta P f μ ν ≤ value P f μ *
            (C * (T:ℝ)^(-(powerIndex α γ + 1/2)) * mass ν + ε)) := by
  obtain ⟨C,hC,H⟩ := all_start_loss_B106.{u} ha hg
  refine ⟨C,hC,?_⟩
  intro T ht S L hS hd ε he
  obtain ⟨ξ₀,R,hξ₀,hR,h⟩ := H T ht S L hS hd ε he
  refine ⟨ξ₀,R,hξ₀,hR,?_⟩
  intro r hξ hr P hs f hf μ ν
  refine ⟨(hs.delta_heat ⟨ha.1,ha.2,hg.1,hg.2⟩ ht (hS _ hf) μ ν).1,?_⟩
  intro hp
  refine (sub_le_sub_left hp (value P f μ)).trans ?_
  rw [←mul_one_sub]
  exact mul_le_mul_of_nonneg_left (h r hξ hr P hs f hf ν) (value_nn P f μ)

theorem short_laplace_moving {α γ : ℝ} (ha : 1 < α ∧ α ≤ 2)
    (hg : 1/α ≤ γ ∧ γ < 1) (mesh : Passage22.{u} ha hg) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (T : ℝ≥0), 0 < T →
      ∀ (r : ℕ → Regularization α) (q : ℕ → ℝ → Regularization α)
        (P : ℕ → ℝ → Terminal), Vanishing r →
      ∀ a c B : ℝ, 0 < a → 0 < c → 0 ≤ B →
      (∀ n b, |b| ≤ B → (q n b).ξ = a * (r n).ξ) →
      (∀ n b, |b| ≤ B → ∀ x, c*x+b ∈ (r n).D → x ∈ (q n b).D) →
      (∀ n b, |b| ≤ B → SchemeTerminal.{u} (q n b) γ T (P n b)) →
      ∀ f L, Test f L → UniformDecay {f} →
      ∀ A d M : ℝ, 0 < A → 0 < d →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ b : ℝ, |b| ≤ B →
      ∀ z : ℝ, |z| ≤ M → ∀ μ ν, let g := fun x => A * f (d*(x-z))
      0 ≤ delta (P n b) g μ ν ∧ delta (P n b) g μ ν ≤ value (P n b) g μ *
        (C * (T:ℝ)^(-(powerIndex α γ + 1/2)) * mass ν + ε) :=
  short_laplace_moving_origins ha hg (passage11_production.{u} ha hg) mesh

end Unified.Laplace30
