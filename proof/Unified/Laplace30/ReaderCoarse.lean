import Unified.Laplace30.ReaderShort

/-! Coarse upper and lower prices in B106 notation, with precisely
the closed unit interval in the upper estimate. -/
open MeasureTheory ProbabilityTheory Set Filter Real SheTheorem
open Unified.Local16 Unified.Local18 Unified.Local18.Focus Unified.Local17.Physical
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Laplace30.Coarse

universe u
set_option maxHeartbeats 1550000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {E : Type} [MeasurableSpace E] {ρ : Measure E} {f : Strong.Reader E}
    {α γ R η H ε : ℝ}


theorem reader_lower {C₀ : ℝ} (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (hH : 32 ≤ H) (hC₀ : 0 ≤ C₀) :
    let e := 2/(α-α*γ)
    ∃ U : ℝ, 0 < U ∧ ∀ (b : Strong.Fixed α) (t : ℝ≥0), 1 ≤ t → t ≤ 2 →
      ∀ (E : Type) [MeasurableSpace E] (ρ : Measure E) (f : Strong.Reader E),
      Measurable f → SchemeTerminal.{u} (ofFixed b) γ t (readLaw ρ f t) →
      LocalizedIto.{u} (ofFixed b) γ t →
      ∀ R η : ℝ, 2 ≤ R → 0 < η → η ≤ 1 → b.ξ ≤ η →
      Icc (-(R+Real.sqrt (24*e))) (R+Real.sqrt (24*e)) ⊆ b.A →
      ∀ μ : State, (∫ x, heatKernel H x ∂μ.toMeasure) ≤ C₀ →
        exp (-(U*(1+R+exp (R^2/H)))) ≤ windowPrice ρ f t (Metric.ball 0 R) η μ := by
  obtain ⟨U,hU,h⟩ := actual_coarse_lower.{u} ha hg hH hC₀
  refine ⟨U,hU,?_⟩
  intro b t ht ht' E m ρ f mf hs hi R η hR hη hη' hξ hA μ hm
  rw [←window_price_eq mf t hη measurableSet_ball]
  exact h (ofFixed b) t (by exact_mod_cast ht) (by exact_mod_cast ht') _ hs hi
    μ hm R η hR hη hη' hξ hA

theorem reader_upper {c C : ℝ} (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (hc : 0 < c) (hC : 0 < C) (b : Strong.Fixed α) (t : ℝ≥0) (ht : 1 ≤ t) (ht' : t ≤ 2)
    (mf : Measurable f) (hs : SchemeTerminal.{u} (ofFixed b) γ t (readLaw ρ f t))
    (hbr : BridgeHalf.{u} (ofFixed b) γ t c C)
    (π₀ : ProbabilityMeasure ℝ) (hi : Integrable (fun y : ℝ => y^2) (π₀ : Measure ℝ))
    (hm : (∫ y, y^2 ∂(π₀ : Measure ℝ)) ≤ 1)
    {A η : ℝ} (hA : 1 ≤ A) (hη : 0 < η) :
    let d := coarseRate 1 c (powerIndex α γ) γ
    windowPrice ρ f t (Icc (-1:ℝ) 1) η (A.toNNReal • π₀.toFiniteMeasure) ≤
      2*C * exp (-(d*A^(1-γ))) + exp (-(2*d*A/η)) := by
  have hj : Icc (-1:ℝ) 1 ⊆ Icc (-2:ℝ) 2 :=
    Icc_subset_Icc (by norm_num) (by norm_num)
  have hl : volume.real (Icc (-1:ℝ) 1) = 2 := by
    rw [Real.volume_real_Icc]
    norm_num
  have h := actual_coarse_upper ha hg zero_le_one hc hC
    (by exact_mod_cast ht : 1 ≤ (t:ℝ)) (by exact_mod_cast ht' : (t:ℝ) ≤ 2)
    hs hbr π₀.toFiniteMeasure π₀.property hi hm measurableSet_Icc hj
    (by rw [hl]; norm_num) hη hA
  dsimp only at h ⊢
  rw [window_price_eq mf t hη measurableSet_Icc,hl,mul_comm _ (2:ℝ),←mul_assoc] at h
  exact h

end Unified.Laplace30.Coarse
