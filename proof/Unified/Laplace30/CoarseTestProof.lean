import DotL11OriginalIncrement

/-! Three ordinary coarse estimates with the original explicit coefficient
thresholds. Their constants are chosen separately to preserve exactly
the required dependence. -/
open MeasureTheory ProbabilityTheory Set Filter Real SheTheorem
open Unified Unified.Local16 Unified.Local17.Physical
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Laplace30.Coarse
universe u
set_option maxHeartbeats 2250000
set_option synthInstance.maxHeartbeats 250000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {α γ H C₂ : ℝ} {T : ℝ≥0} {r : Regularization α} {K : Terminal}


open DotIntegrals.Localized.Link30.FixedGrid

theorem coarse_lower_actual {C₀ : ℝ} (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (hH : 32 ≤ H) (hC : 0 ≤ C₀) :
    let e := 2/(α-α*γ)
    ∃ C : ℝ, 0 < C ∧ ∀ (r : Regularization α) (T : ℝ≥0), 1 ≤ (T:ℝ) → (T:ℝ) ≤ 2 →
      ∀ K : Terminal, SchemeTerminal.{u} r γ T K →
      ∀ μ : State, (∫ y, heatKernel H y ∂μ.toMeasure) ≤ C₀ →
      ∀ R η : ℝ, 2 ≤ R → 0 < η → η ≤ 1 → r.ξ ≤ η →
      Icc (-(R+Real.sqrt (24*e))) (R+Real.sqrt (24*e)) ⊆ r.D →
      exp (-(C*(1+R+exp (R^2/H)))) ≤ value K (windowTest (Metric.ball 0 R) η) μ :=
  lower_all ha hg hH hC (actual_ordinary_formula ⟨ha.1,ha.2,hg.1,hg.2⟩)

theorem coarse_upper_actual {B : ℝ}
    (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) (hB : 0 ≤ B) :
    ∃ d C : ℝ, 0 < d ∧ 0 < C ∧
      ∀ (r : Regularization α) (T : ℝ≥0), 1 ≤ (T:ℝ) → (T:ℝ) ≤ 2 →
      ∀ K : Terminal, SchemeTerminal.{u} r γ T K →
      ∀ π₀ : State, IsProbabilityMeasure π₀.toMeasure →
      Integrable (fun y : ℝ => y^2) π₀.toMeasure → (∫ y, y^2 ∂π₀.toMeasure) ≤ B →
      ∀ J : Set ℝ, MeasurableSet J → J ⊆ Icc (-2:ℝ) 2 → 0 < volume.real J →
      ∀ η A : ℝ, 0 < η → 1 ≤ A →
      value K (windowTest J η) (A.toNNReal • π₀) ≤
        C * exp (-(d*A^(1-γ))) + exp (-(d*A*volume.real J/η)) :=
  upper_all ha hg hB (actual_uniform_bridge ⟨ha.1,ha.2,hg.1,hg.2⟩)

theorem coarse_increment_actual {C₀ B : ℝ}
    (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (hH : 32 ≤ H) (hC₀ : 0 ≤ C₀) (hB : 0 ≤ B) :
    let e := 2/(α-α*γ)
    ∃ b : ℝ, 0 < b ∧
      ∀ (r : Regularization α) (T : ℝ≥0), 1 ≤ (T:ℝ) → (T:ℝ) ≤ 2 →
      ∀ K : Terminal, SchemeTerminal.{u} r γ T K → ∀ μ π₀ : State,
      (∫ y, heatKernel H y ∂μ.toMeasure) ≤ C₀ → IsProbabilityMeasure π₀.toMeasure →
      Integrable (fun y : ℝ => y^2) π₀.toMeasure → (∫ y, y^2 ∂π₀.toMeasure) ≤ B →
      ∀ J : Set ℝ, MeasurableSet J → J ⊆ Icc (-2:ℝ) 2 →
      ∀ η z : ℝ, 0 < η → η ≤ 1 → η ≤ volume.real J → z ∈ Icc (0:ℝ) 1 → r.ξ ≤ η →
      Icc (-(3+Real.sqrt (24*e))) (3+Real.sqrt (24*e)) ⊆ r.D →
      b*z ≤ delta K (windowTest J η) μ (z.toNNReal • π₀) := by
  have ok : RootAux.Admissible α γ := ⟨ha.1,ha.2,hg.1,hg.2⟩
  exact increment_of_formula_half ha hg hH hC₀ hB
    (actual_ordinary_formula ok) (actual_uniform_bridge ok)

theorem coarse_test_proof (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) :
    let e := 2/(α-α*γ)
    (∀ H C₀ : ℝ, 32 ≤ H → 0 ≤ C₀ →
    ∃ C : ℝ, 0 < C ∧ ∀ (r : Regularization α) (T : ℝ≥0), 1 ≤ (T:ℝ) → (T:ℝ) ≤ 2 →
      ∀ K : Terminal, SchemeTerminal.{u} r γ T K →
      ∀ μ : State, (∫ y, heatKernel H y ∂μ.toMeasure) ≤ C₀ →
      ∀ R η : ℝ, 2 ≤ R → 0 < η → η ≤ 1 → r.ξ ≤ η →
      Icc (-(R+Real.sqrt (24*e))) (R+Real.sqrt (24*e)) ⊆ r.D →
      exp (-(C*(1+R+exp (R^2/H)))) ≤ value K (windowTest (Metric.ball 0 R) η) μ) ∧
    (∀ B : ℝ, 0 ≤ B →
    ∃ d C : ℝ, 0 < d ∧ 0 < C ∧
      ∀ (r : Regularization α) (T : ℝ≥0), 1 ≤ (T:ℝ) → (T:ℝ) ≤ 2 →
      ∀ K : Terminal, SchemeTerminal.{u} r γ T K →
      ∀ π₀ : State, IsProbabilityMeasure π₀.toMeasure →
      Integrable (fun y : ℝ => y^2) π₀.toMeasure → (∫ y, y^2 ∂π₀.toMeasure) ≤ B →
      ∀ J : Set ℝ, MeasurableSet J → J ⊆ Icc (-2:ℝ) 2 → 0 < volume.real J →
      ∀ η A : ℝ, 0 < η → 1 ≤ A →
      value K (windowTest J η) (A.toNNReal • π₀) ≤
        C * exp (-(d*A^(1-γ))) + exp (-(d*A*volume.real J/η))) ∧
    (∀ H C₀ B : ℝ, 32 ≤ H → 0 ≤ C₀ → 0 ≤ B →
    ∃ b : ℝ, 0 < b ∧
      ∀ (r : Regularization α) (T : ℝ≥0), 1 ≤ (T:ℝ) → (T:ℝ) ≤ 2 →
      ∀ K : Terminal, SchemeTerminal.{u} r γ T K → ∀ μ π₀ : State,
      (∫ y, heatKernel H y ∂μ.toMeasure) ≤ C₀ → IsProbabilityMeasure π₀.toMeasure →
      Integrable (fun y : ℝ => y^2) π₀.toMeasure → (∫ y, y^2 ∂π₀.toMeasure) ≤ B →
      ∀ J : Set ℝ, MeasurableSet J → J ⊆ Icc (-2:ℝ) 2 →
      ∀ η z : ℝ, 0 < η → η ≤ 1 → η ≤ volume.real J → z ∈ Icc (0:ℝ) 1 → r.ξ ≤ η →
      Icc (-(3+Real.sqrt (24*e))) (3+Real.sqrt (24*e)) ⊆ r.D →
      b*z ≤ delta K (windowTest J η) μ (z.toNNReal • π₀)) :=
  ⟨fun _ _ hH hC => coarse_lower_actual ha hg hH hC,
    fun _ hB => coarse_upper_actual ha hg hB,
    fun _ _ _ hH hC hB => coarse_increment_actual ha hg hH hC hB⟩

end Unified.Laplace30.Coarse
