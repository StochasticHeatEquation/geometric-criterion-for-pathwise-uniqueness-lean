import Unified.Laplace30.VisitNear
open MeasureTheory ProbabilityTheory Set Filter Real SheTheorem
open Unified.Local16 Unified.Local18 Unified.Local18.Focus Unified.Local17.Physical
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Laplace30.Coarse

universe u
set_option maxHeartbeats 1550000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
open ShortTransfer
variable {α γ H C₂ : ℝ}

/-- No extra cutoff requirement in the two-sided increment estimate.
This is why uniform side reads, not merely eventual reads, occur here. -/
theorem window_from_actual {C₀ B c C : ℝ}
    (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (hH : 32 ≤ H) (hC₀ : 0 ≤ C₀) (hB : 0 ≤ B) (hc : 0 < c) (hC : 0 < C)
    (read : StableSides.{u} α γ) :
    let e := 2/(α-α*γ)
    ∃ b : ℝ, 0 < b ∧
      ∀ (r : Regularization α) (T : ℝ≥0), 1 ≤ (T:ℝ) → (T:ℝ) ≤ 2 →
      ∀ K : Terminal, SchemeTerminal.{u} r γ T K → RawIto.{u} r γ T →
      BridgeHalf.{u} r γ T c C → ∀ μ π₀ : State,
      (∫ y, heatKernel H y ∂μ.toMeasure) ≤ C₀ → IsProbabilityMeasure π₀.toMeasure →
      Integrable (fun y : ℝ => y^2) π₀.toMeasure → (∫ y, y^2 ∂π₀.toMeasure) ≤ B →
      ∀ J : Set ℝ, MeasurableSet J → J ⊆ Icc (-2:ℝ) 2 →
      ∀ η z : ℝ, 0 < η → η ≤ 1 → η ≤ volume.real J → z ∈ Icc (0:ℝ) 1 → r.ξ ≤ η →
      Icc (-(3+Real.sqrt (24*e))) (3+Real.sqrt (24*e)) ⊆ r.D →
      b*z ≤ delta K (windowTest J η) μ (z.toNNReal • π₀) := by
  obtain ⟨M,b,hM,hb,h⟩ := window_single_chord.{u} ha hg hH hC₀ hB hc hC
  refine ⟨b,hb,?_⟩
  intro r T ht ht' K hs hi hd μ π₀ hμ hp hm hd' J mj hj η z he he' hl hz hx hD
  have cv := sides_convex ⟨ha.1,ha.2,hg.1,hg.2⟩ read r
    (NNReal.coe_pos.mp (zero_lt_one.trans_le ht)) hs (window_test mj he)
  exact h r T ht ht' K hs hi hd μ π₀ hμ hp hm hd' J mj hj η z he he' hl hz hx hD
    (chord_of_convex cv μ π₀ hM hz)

theorem all_white_reads (γ : ℝ) : StableSides.{u} 2 γ := by
  intro δ h
  exact (δ.property.2.ne h).elim

def UniformBridge (α γ : ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (r : Regularization α) (T : ℝ≥0), 1 ≤ (T:ℝ) → (T:ℝ) ≤ 2 →
      BridgeHalf.{u} r γ T c C

def OrdinaryFormula (α γ : ℝ) : Prop :=
  ∀ (r : Regularization α) (T : ℝ≥0), 1 ≤ (T:ℝ) → (T:ℝ) ≤ 2 → RawIto.{u} r γ T

theorem UniformBridge.unit (h : UniformBridge.{u} α γ) : UnitHalf.{u} α γ := by
  obtain ⟨c,C,hc,hC,g⟩ := h
  exact ⟨c,C,hc,hC,fun r => g r 1 le_rfl (by norm_num)⟩

theorem uniform_bridge_of_descent
    (h : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (r : Regularization α) (T : ℝ≥0), 1 ≤ (T:ℝ) → (T:ℝ) ≤ 2 →
        BridgeDescent.{u} r γ T c C) : UniformBridge.{u} α γ := by
  obtain ⟨c,C,hc,hC,g⟩ := h
  exact ⟨c,C,hc,hC,fun r T ht ht' => (g r T ht ht').half⟩

theorem ordinary_formula_of_martingale
    (h : ∀ (r : Regularization α) (T : ℝ≥0), 0 < T → MartingaleIto.{u} r γ T) :
    OrdinaryFormula.{u} α γ :=
  fun r T ht _ => (h r T (NNReal.coe_pos.mp (zero_lt_one.trans_le ht))).raw

theorem upper_all {B : ℝ}
    (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) (hB : 0 ≤ B)
    (bridge : UniformBridge.{u} α γ) :
    ∃ d C : ℝ, 0 < d ∧ 0 < C ∧
      ∀ (r : Regularization α) (T : ℝ≥0), 1 ≤ (T:ℝ) → (T:ℝ) ≤ 2 →
      ∀ K : Terminal, SchemeTerminal.{u} r γ T K →
      ∀ π₀ : State, IsProbabilityMeasure π₀.toMeasure →
      Integrable (fun y : ℝ => y^2) π₀.toMeasure → (∫ y, y^2 ∂π₀.toMeasure) ≤ B →
      ∀ J : Set ℝ, MeasurableSet J → J ⊆ Icc (-2:ℝ) 2 → 0 < volume.real J →
      ∀ η A : ℝ, 0 < η → 1 ≤ A →
      value K (windowTest J η) (A.toNNReal • π₀) ≤
        C * exp (-(d*A^(1-γ))) + exp (-(d*A*volume.real J/η)) := by
  obtain ⟨c,C,hc,hC,g⟩ := bridge
  refine ⟨_,2*C,coarseRate_pos B hc (powerIndex α γ) γ,by positivity,?_⟩
  intro r T ht ht' K hs π₀ hp hi hm J mj hj hl η A he hA
  exact actual_coarse_upper ha hg hB hc hC ht ht' hs (g r T ht ht')
    π₀ hp hi hm mj hj hl he hA

theorem lower_all {C₀ : ℝ} (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (hH : 32 ≤ H) (hC : 0 ≤ C₀) (formula : OrdinaryFormula.{u} α γ) :
    let e := 2/(α-α*γ)
    ∃ C : ℝ, 0 < C ∧ ∀ (r : Regularization α) (T : ℝ≥0), 1 ≤ (T:ℝ) → (T:ℝ) ≤ 2 →
      ∀ K : Terminal, SchemeTerminal.{u} r γ T K →
      ∀ μ : State, (∫ y, heatKernel H y ∂μ.toMeasure) ≤ C₀ →
      ∀ R η : ℝ, 2 ≤ R → 0 < η → η ≤ 1 → r.ξ ≤ η →
      Icc (-(R+Real.sqrt (24*e))) (R+Real.sqrt (24*e)) ⊆ r.D →
      exp (-(C*(1+R+exp (R^2/H)))) ≤ value K (windowTest (Metric.ball 0 R) η) μ := by
  obtain ⟨C,hC,h⟩ := coarse_lower_raw.{u} ha hg hH hC
  exact ⟨C,hC,fun r T ht ht' K hs => h r T ht ht' K hs (formula r T ht ht')⟩

theorem increment_all {C₀ B : ℝ}
    (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (hH : 32 ≤ H) (hC₀ : 0 ≤ C₀) (hB : 0 ≤ B)
    (read : StableSides.{u} α γ) (formula : OrdinaryFormula.{u} α γ)
    (bridge : UniformBridge.{u} α γ) :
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
  obtain ⟨c,C,hc,hC,g⟩ := bridge
  obtain ⟨b,hb,h⟩ := window_from_actual ha hg hH hC₀ hB hc hC read
  exact ⟨b,hb,fun r T ht ht' K hs =>
    h r T ht ht' K hs (formula r T ht ht') (g r T ht ht')⟩

end Unified.Laplace30.Coarse
