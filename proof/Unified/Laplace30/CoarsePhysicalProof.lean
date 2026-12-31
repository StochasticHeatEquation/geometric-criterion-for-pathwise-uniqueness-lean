import Unified.Laplace30.CoarseTestProof

/-! Direct path formulations of the three estimates. The input is the
original regularized equation on the given driver at the stated starts. -/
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



theorem coarse_lower_physical {C₀ : ℝ} (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (hH : 32 ≤ H) (hC : 0 ≤ C₀) :
    let e := 2/(α-α*γ)
    ∃ C : ℝ, 0 < C ∧ ∀ (r : Regularization α) (T : ℝ≥0), 1 ≤ (T:ℝ) → (T:ℝ) ≤ 2 →
      ∀ (Ω : Type u) [m : MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
        (F : Filtration ℝ≥0 m) [F.IsComplete Q] [F.IsRightContinuous]
        (D : ClockRoot.Driver Q F α),
      ∀ μ : State, (∫ y, heatKernel H y ∂μ.toMeasure) ≤ C₀ →
      ∀ R η : ℝ, 2 ≤ R → 0 < η → η ≤ 1 → r.ξ ≤ η →
      Icc (-(R+Real.sqrt (24*e))) (R+Real.sqrt (24*e)) ⊆ r.D →
      ∀ (X : Paths.Process Ω) (a : Paths.Field Ω), SchemePath D r.scheme γ μ X a →
      exp (-(C*(1+R+exp (R^2/H)))) ≤ ∫ ω, payoff (windowTest (Metric.ball 0 R) η) (X T ω) ∂Q := by
  obtain ⟨C,hC',h⟩ := coarse_lower_actual.{u} ha hg hH hC
  refine ⟨C,hC',?_⟩
  intro r T hl hu Ω m Q ip F iF jF D μ hμ R η hR he he' hr hD X a hx
  obtain ⟨P,hs,law⟩ := terminal_family_B106 D r ⟨ha.1,ha.2,hg.1,hg.2⟩ T
  have hp : Measurable (payoff (windowTest (Metric.ball 0 R) η)) :=
    (window_test measurableSet_ball he).obs_meas.neg.exp
  have mx := ((scheme_data hx).adapted T).mono (F.le T) le_rfl
  have e := h r T hl hu P hs μ hμ R η hR he he' hr hD
  rw [value,law μ X a hx,integral_map mx.aemeasurable hp.aestronglyMeasurable] at e
  exact e

theorem coarse_upper_physical {B : ℝ}
    (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) (hB : 0 ≤ B) :
    ∃ d C : ℝ, 0 < d ∧ 0 < C ∧
      ∀ (r : Regularization α) (T : ℝ≥0), 1 ≤ (T:ℝ) → (T:ℝ) ≤ 2 →
      ∀ (Ω : Type u) [m : MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
        (F : Filtration ℝ≥0 m) [F.IsComplete Q] [F.IsRightContinuous]
        (D : ClockRoot.Driver Q F α),
      ∀ π₀ : State, IsProbabilityMeasure π₀.toMeasure →
      Integrable (fun y : ℝ => y^2) π₀.toMeasure → (∫ y, y^2 ∂π₀.toMeasure) ≤ B →
      ∀ J : Set ℝ, MeasurableSet J → J ⊆ Icc (-2:ℝ) 2 → 0 < volume.real J →
      ∀ η A : ℝ, 0 < η → 1 ≤ A →
      ∀ (X : Paths.Process Ω) (a : Paths.Field Ω),
      SchemePath D r.scheme γ (A.toNNReal • π₀) X a →
      (∫ ω, payoff (windowTest J η) (X T ω) ∂Q) ≤
        C * exp (-(d*A^(1-γ))) + exp (-(d*A*volume.real J/η)) := by
  obtain ⟨d,C,hd,hC,h⟩ := coarse_upper_actual.{u} ha hg hB
  refine ⟨d,C,hd,hC,?_⟩
  intro r T hl hu Ω m Q ip F iF jF D π₀ hπ hi hm J mj hj hJ η A he hA X a hx
  obtain ⟨P,hs,law⟩ := terminal_family_B106 D r ⟨ha.1,ha.2,hg.1,hg.2⟩ T
  have hp : Measurable (payoff (windowTest J η)) :=
    (window_test mj he).obs_meas.neg.exp
  have mx := ((scheme_data hx).adapted T).mono (F.le T) le_rfl
  have e := h r T hl hu P hs π₀ hπ hi hm J mj hj hJ η A he hA
  rw [value,law _ X a hx,integral_map mx.aemeasurable hp.aestronglyMeasurable] at e
  exact e

theorem coarse_increment_physical {C₀ B : ℝ}
    (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (hH : 32 ≤ H) (hC₀ : 0 ≤ C₀) (hB : 0 ≤ B) :
    let e := 2/(α-α*γ)
    ∃ b : ℝ, 0 < b ∧
      ∀ (r : Regularization α) (T : ℝ≥0), 1 ≤ (T:ℝ) → (T:ℝ) ≤ 2 →
      ∀ (Ω : Type u) [m : MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
        (F : Filtration ℝ≥0 m) [F.IsComplete Q] [F.IsRightContinuous]
        (D : ClockRoot.Driver Q F α),
      ∀ μ π₀ : State,
      (∫ y, heatKernel H y ∂μ.toMeasure) ≤ C₀ → IsProbabilityMeasure π₀.toMeasure →
      Integrable (fun y : ℝ => y^2) π₀.toMeasure → (∫ y, y^2 ∂π₀.toMeasure) ≤ B →
      ∀ J : Set ℝ, MeasurableSet J → J ⊆ Icc (-2:ℝ) 2 →
      ∀ η z : ℝ, 0 < η → η ≤ 1 → η ≤ volume.real J → z ∈ Icc (0:ℝ) 1 → r.ξ ≤ η →
      Icc (-(3+Real.sqrt (24*e))) (3+Real.sqrt (24*e)) ⊆ r.D →
      ∀ (X Y : Paths.Process Ω) (a d : Paths.Field Ω),
      SchemePath D r.scheme γ (μ + z.toNNReal • π₀) X a → SchemePath D r.scheme γ μ Y d →
      b*z ≤ (∫ ω, payoff (windowTest J η) (Y T ω) ∂Q) -
        (∫ ω, payoff (windowTest J η) (X T ω) ∂Q) := by
  obtain ⟨b,hb,h⟩ := coarse_increment_actual.{u} ha hg hH hC₀ hB
  refine ⟨b,hb,?_⟩
  intro r T hl hu Ω m Q ip F iF jF D μ π₀ hμ hπ hi hm J mj hj η z he he' hJ hz hr hD X Y a d hx hy
  obtain ⟨P,hs,law⟩ := terminal_family_B106 D r ⟨ha.1,ha.2,hg.1,hg.2⟩ T
  have hp : Measurable (payoff (windowTest J η)) :=
    (window_test mj he).obs_meas.neg.exp
  have mx := ((scheme_data hx).adapted T).mono (F.le T) le_rfl
  have my := ((scheme_data hy).adapted T).mono (F.le T) le_rfl
  have e := h r T hl hu P hs μ π₀ hμ hπ hi hm J mj hj η z he he' hJ hz hr hD
  unfold delta value at e
  rw [law _ X a hx,law _ Y d hy,integral_map mx.aemeasurable hp.aestronglyMeasurable,
    integral_map my.aemeasurable hp.aestronglyMeasurable] at e
  exact e

end Unified.Laplace30.Coarse
