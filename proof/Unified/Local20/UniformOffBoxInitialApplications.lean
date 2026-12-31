import Unified.Local20.UniformOffBoxInitial

open Filter Set MeasureTheory ProbabilityTheory Unified SheTheorem CriticalGeometry
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local18
open Unified.Local17.Physical
local notation "FM" => FiniteMeasure ℝ
universe v
variable {γ H B A₁ A₂ : ℝ}
theorem white_initial_uniform_off_box_error (hg : 1/2 ≤ γ ∧ γ < 1)
    (hH : 0 ≤ H) (hB : 0 ≤ B) (p₁ : 0 < A₁) (p₂ : 0 < A₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∃ L₀ : ℝ, 0 < L₀ ∧
      ∀ {Ω : Type v} {A : MeasurableSpace Ω} [m : MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P] {W₁ W₂ : WhiteNoise P F}
      {ξ₁ ξ₂ : Ω → FM} {X Y : Paths.Process Ω} {u v : Paths.Field Ω},
      A ≤ F 0 → Measurable[A] ξ₁ → Measurable[A] ξ₂ →
      Shift.WhiteEvolution W₁ γ ξ₁ X u → Shift.WhiteEvolution W₂ γ ξ₂ Y v →
      ∀ (R : Ω → ℝ × ℝ → ℝ) (E : Ω → ℝ),
        InitialTwoCapResidual P u v R γ H B → Measurable[A] E →
        (∀ᵐ w ∂P, E w ≤ A₁*min (windowHeatSup (ξ₁ w)) (windowHeatSup (ξ₂ w))) →
        (∀ᵐ w ∂P, E w ≤ A₂*P[initialClock 2 R | A] w^(1/2:ℝ)) →
        InitialOffBoxConclusion P ξ₁ ξ₂ E C ε L₀ := by
  obtain ⟨C,pC,h⟩ := initial_uniform_off_box_error (white_actual_zero_universe hg) (by norm_num) le_rfl hH hB p₁ p₂
  refine ⟨C,pC,?_⟩
  intro ε pε
  obtain ⟨L₀,pL₀,k⟩ := h ε pε
  refine ⟨L₀,pL₀,?_⟩
  intro Ω A m P prob F rc co W₁ W₂ ξ₁ ξ₂ X Y u v hA hξ₁ hξ₂ s₁ s₂
  exact k hA hξ₁ hξ₂ s₁.paths s₂.paths
    (fun t f hf hi => white_random_state_projection hA hξ₁ s₁ t hf hi)
    (fun t f hf hi => white_random_state_projection hA hξ₂ s₂ t hf hi)

theorem jump_initial_uniform_off_box_error {a : Stable.Index} (hg : 1/a.val ≤ γ ∧ γ < 1)
    (hH : 0 ≤ H) (hB : 0 ≤ B) (p₁ : 0 < A₁) (p₂ : 0 < A₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∃ L₀ : ℝ, 0 < L₀ ∧
      ∀ {Ω : Type v} {A : MeasurableSpace Ω} [m : MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P] {D₁ D₂ : Stable.MarkedPRM a P F}
      {ξ₁ ξ₂ : Ω → FM} {X Y : Paths.Process Ω} {u v : Paths.Field Ω},
      A ≤ F 0 → Measurable[A] ξ₁ → Measurable[A] ξ₂ →
      Shift.JumpEvolution D₁ γ ξ₁ X u → Shift.JumpEvolution D₂ γ ξ₂ Y v →
      ∀ (R : Ω → ℝ × ℝ → ℝ) (E : Ω → ℝ),
        InitialTwoCapResidual P u v R γ H B → Measurable[A] E →
        (∀ᵐ w ∂P, E w ≤ A₁*min (windowHeatSup (ξ₁ w)) (windowHeatSup (ξ₂ w))) →
        (∀ᵐ w ∂P, E w ≤ A₂*P[initialClock a.val R | A] w^(1/a.val)) →
        InitialOffBoxConclusion P ξ₁ ξ₂ E C ε L₀ := by
  obtain ⟨C,pC,h⟩ := initial_uniform_off_box_error (jump_actual_zero_universe (a:=a) hg) a.property.1 a.property.2.le hH hB p₁ p₂
  refine ⟨C,pC,?_⟩
  intro ε pε
  obtain ⟨L₀,pL₀,k⟩ := h ε pε
  refine ⟨L₀,pL₀,?_⟩
  intro Ω A m P prob F rc co W₁ W₂ ξ₁ ξ₂ X Y u v hA hξ₁ hξ₂ s₁ s₂
  exact k hA hξ₁ hξ₂ s₁.paths s₂.paths
    (fun t f hf hi => jump_random_state_projection hA hξ₁ s₁ t hf hi)
    (fun t f hf hi => jump_random_state_projection hA hξ₂ s₂ t hf hi)


end Unified.Local18
#print axioms Unified.Local18.white_initial_uniform_off_box_error
#print axioms Unified.Local18.jump_initial_uniform_off_box_error
#check @Unified.Local18.white_initial_uniform_off_box_error
#check @Unified.Local18.jump_initial_uniform_off_box_error
