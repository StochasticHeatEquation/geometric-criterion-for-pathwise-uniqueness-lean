import Unified.Laplace30.CoarseTestProof

/-! Exact reader prices in the notation used by the moving-grid estimates. -/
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


open Local18 Local18.Focus ShortTransfer

theorem short_reader_actual (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (E : Type) [MeasurableSpace E]
      (l : Filter (Strong.Fixed α)) (P : Strong.Fixed α → Measure E)
      (F : Strong.Fixed α → Strong.Reader E),
      (∀ ξ : ℝ, 0 < ξ → ∀ M : ℝ, ∀ᶠ b in l, b.ξ ≤ ξ ∧ Icc (-M) M ⊆ b.A) →
      (∀ b, Measurable (F b)) →
      (∀ b s, SchemeTerminal.{u} (ofFixed b) γ s (readLaw (P b) (F b) s)) →
      ∀ R η H ε : ℝ, 0 < η → 0 < H → 0 ≤ ε →
      ∀ s : ℝ≥0, 0 < s → ∀ δ : ℝ, 0 < δ → ∀ᶠ b in l,
      ∀ x y : State, x.toMeasure ≤ y.toMeasure →
        fullPrice (P b) (F b) s R η H ε x - fullPrice (P b) (F b) s R η H ε y ≤
          fullPrice (P b) (F b) s R η H ε x *
            (C * (s:ℝ)^(-(powerIndex α γ + 1/2)) *
              (y.toMeasure.real univ - x.toMeasure.real univ) + δ) :=
  reader_grid_short ha hg (vanishing_actual ⟨ha.1,ha.2,hg.1,hg.2⟩)

theorem coarse_reader_lower {C₀ : ℝ} (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (hH : 32 ≤ H) (hC₀ : 0 ≤ C₀) :
    let e := 2/(α-α*γ)
    ∃ U : ℝ, 0 < U ∧ ∀ (b : Strong.Fixed α) (t : ℝ≥0), 1 ≤ t → t ≤ 2 →
      ∀ (E : Type) [MeasurableSpace E] (ρ : Measure E) (f : Strong.Reader E),
      Measurable f → SchemeTerminal.{u} (ofFixed b) γ t (readLaw ρ f t) →
      ∀ R η : ℝ, 2 ≤ R → 0 < η → η ≤ 1 → b.ξ ≤ η →
      Icc (-(R+Real.sqrt (24*e))) (R+Real.sqrt (24*e)) ⊆ b.A →
      ∀ μ : State, (∫ x, heatKernel H x ∂μ.toMeasure) ≤ C₀ →
        exp (-(U*(1+R+exp (R^2/H)))) ≤ windowPrice ρ f t (Metric.ball 0 R) η μ := by
  obtain ⟨U,hU,h⟩ := coarse_lower_actual.{u} ha hg hH hC₀
  refine ⟨U,hU,?_⟩
  intro b t ht ht' E m ρ f mf hs R η hR hη hη' hξ hA μ hm
  rw [←window_price_eq mf t hη measurableSet_ball]
  exact h (ofFixed b) t (by exact_mod_cast ht) (by exact_mod_cast ht') _ hs
    μ hm R η hR hη hη' hξ hA

theorem coarse_reader_upper {B : ℝ}
    (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) (hB : 0 ≤ B) :
    ∃ d C : ℝ, 0 < d ∧ 0 < C ∧
      ∀ (b₀ : Strong.Fixed α) (t : ℝ≥0), 1 ≤ t → t ≤ 2 →
      ∀ (E : Type) [MeasurableSpace E] (ρ : Measure E) (f : Strong.Reader E),
      Measurable f → SchemeTerminal.{u} (ofFixed b₀) γ t (readLaw ρ f t) →
      ∀ π₀ : State, IsProbabilityMeasure π₀.toMeasure →
      Integrable (fun y : ℝ => y^2) π₀.toMeasure → (∫ y, y^2 ∂π₀.toMeasure) ≤ B →
      ∀ J : Set ℝ, MeasurableSet J → J ⊆ Icc (-2:ℝ) 2 → 0 < volume.real J →
      ∀ η A : ℝ, 0 < η → 1 ≤ A →
      windowPrice ρ f t J η (A.toNNReal • π₀) ≤
        C * exp (-(d*A^(1-γ))) + exp (-(d*A*volume.real J/η)) := by
  obtain ⟨d,C,hd,hC,h⟩ := coarse_upper_actual.{u} ha hg hB
  refine ⟨d,C,hd,hC,?_⟩
  intro b t ht ht' E m ρ f mf hs π₀ hπ hi hm J mj hj hJ η A he hA
  rw [←window_price_eq mf t he mj]
  exact h (ofFixed b) t (by exact_mod_cast ht) (by exact_mod_cast ht') _ hs
    π₀ hπ hi hm J mj hj hJ η A he hA

theorem coarse_reader_increment {C₀ B : ℝ}
    (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (hH : 32 ≤ H) (hC₀ : 0 ≤ C₀) (hB : 0 ≤ B) :
    let e := 2/(α-α*γ)
    ∃ b : ℝ, 0 < b ∧
      ∀ (b₀ : Strong.Fixed α) (t : ℝ≥0), 1 ≤ t → t ≤ 2 →
      ∀ (E : Type) [MeasurableSpace E] (ρ : Measure E) (f : Strong.Reader E),
      Measurable f → SchemeTerminal.{u} (ofFixed b₀) γ t (readLaw ρ f t) → ∀ μ π₀ : State,
      (∫ y, heatKernel H y ∂μ.toMeasure) ≤ C₀ → IsProbabilityMeasure π₀.toMeasure →
      Integrable (fun y : ℝ => y^2) π₀.toMeasure → (∫ y, y^2 ∂π₀.toMeasure) ≤ B →
      ∀ J : Set ℝ, MeasurableSet J → J ⊆ Icc (-2:ℝ) 2 →
      ∀ η z : ℝ, 0 < η → η ≤ 1 → η ≤ volume.real J → z ∈ Icc (0:ℝ) 1 → b₀.ξ ≤ η →
      Icc (-(3+Real.sqrt (24*e))) (3+Real.sqrt (24*e)) ⊆ b₀.A →
      b*z ≤ windowPrice ρ f t J η μ - windowPrice ρ f t J η (μ + z.toNNReal • π₀) := by
  obtain ⟨b,hb,h⟩ := coarse_increment_actual.{u} ha hg hH hC₀ hB
  refine ⟨b,hb,?_⟩
  intro G t ht ht' E m ρ f mf hs μ π₀ hμ hπ hi hm J mj hj η z he he' hJ hz hr hD
  rw [←window_price_eq mf t he mj,←window_price_eq mf t he mj]
  exact h (ofFixed G) t (by exact_mod_cast ht) (by exact_mod_cast ht') _ hs
    μ π₀ hμ hπ hi hm J mj hj η z he he' hJ hz hr hD

end Unified.Laplace30.Coarse
