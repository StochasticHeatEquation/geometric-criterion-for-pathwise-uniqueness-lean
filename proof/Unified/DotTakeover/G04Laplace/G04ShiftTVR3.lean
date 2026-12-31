import Unified.DotTakeover.G04Laplace.G04ShiftVariationR4
open MeasureTheory Set Filter SheTheorem Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional SHEClosed.Weighted
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 1000000
namespace SHEClosed.Actual
open Unified.Stable

theorem terminal_tail_cost_zero {a : ℝ} (ha : 0 < a) (ha' : a ≤ 2)
    {M K : ℝ≥0∞} (hM : M ≠ ∞) (hK : K ≠ ∞) :
    Tendsto (fun δ : ℝ≥0 => K*(ENNReal.ofReal (bracket a*(δ:ℝ)^((3-a)/2))*M)^(1/a:ℝ))
      (𝓝[>] 0) (𝓝 0) := by
  have hp : 0 < (3-a)/2 := by linarith
  have hδ : Tendsto (fun δ : ℝ≥0 => (δ:ℝ)) (𝓝[>] 0) (𝓝 0) :=
    NNReal.continuous_coe.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hpow := (Real.continuousAt_rpow_const 0 ((3-a)/2) (Or.inr hp.le)).tendsto.comp hδ
  simp only [Real.zero_rpow hp.ne',Function.comp_def] at hpow
  have hp1 := ENNReal.tendsto_ofReal (hpow.const_mul (bracket a))
  simp only [mul_zero,ENNReal.ofReal_zero] at hp1
  have hp2 := ENNReal.Tendsto.mul_const hp1 (Or.inr hM)
  simp only [zero_mul] at hp2
  have hp3 := hp2.ennrpow_const (1/a:ℝ)
  rw [ENNReal.zero_rpow_of_pos (by positivity : 0 < 1/a)] at hp3
  have hp4 := ENNReal.Tendsto.const_mul hp3 (Or.inr hK)
  simpa only [mul_zero] using hp4

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {u : Paths.Field Ω} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    {W : WhiteNoise P F} {α : Stable.Index} {D : Stable.MarkedPRM α P F} {γ : ℝ}

/-- Exact original total variation limit after any deterministic restart,
including r=0, for the stable weak solution. No conditioning changes law. -/
theorem stable_shifted_tv (h : Stable.LocalWeakSolution D γ μ X u) (r : ℝ≥0) :
    Tendsto (fun δ : ℝ≥0 => ∫⁻ ω, variation (X r ω) (X (r+δ) ω) δ ∂P)
      (𝓝[>] 0) (𝓝 0) := by
  by_cases hr : r = 0
  · subst r
    apply (stable_tv h).congr
    intro δ
    apply lintegral_congr_ae
    filter_upwards [h.paths.initial] with ω hw
    simp [hw]
  have hr' : 0 < r := pos_of_ne_zero hr
  obtain ⟨M,hM,hm⟩ := stable_shifted_pointwise h hr'
  let K := ENNReal.ofReal (Tail.stableConst (finiteConstant α).toReal α.val 1)
  let cost := fun δ : ℝ≥0 => K*(ENNReal.ofReal (bracket α.val*(δ:ℝ)^((3-α.val)/2))*M)^(1/α.val:ℝ)
  have hc : Tendsto cost (𝓝[>] 0) (𝓝 0) :=
    terminal_tail_cost_zero (zero_lt_one.trans α.property.1) α.property.2.le hM ENNReal.ofReal_ne_top
  refine shifted_variation_limit (μ:=μ) h.paths.adapted hr'
    (k:=scaling α.val γ) (γ:=γ) (qs:=Ico 1 α.val) (C:=jumpBound α γ) ?_ ?_ ?_ cost hc ?_
  · intro δ hδ x
    exact ((stable_terminal h (hr'.trans_le (le_add_of_nonneg_right (bot_le : (0:ℝ≥0) ≤ δ)))).2 x).1
  · intro δ hδ
    exact stable_density h (hr'.trans_le (le_add_of_nonneg_right (bot_le : (0:ℝ≥0) ≤ δ)))
  · intro δ hδ x
    exact stable_before h (lt_add_of_pos_right r hδ) x
  · intro δ hδ hδ1 x
    have hrt : r < r+δ := lt_add_of_pos_right _ hδ
    have he := hm (r+δ) hrt (add_le_add (le_rfl : r ≤ r) hδ1) x
    simpa [shiftedError,cost,K,NNReal.coe_add] using he

/-- Exact original total variation limit after every deterministic restart
for the Gaussian weak solution, including r=0. -/
theorem gaussian_shifted_tv (h : Gaussian.WeakSolution W γ μ X u) (r : ℝ≥0) :
    Tendsto (fun δ : ℝ≥0 => ∫⁻ ω, variation (X r ω) (X (r+δ) ω) δ ∂P)
      (𝓝[>] 0) (𝓝 0) := by
  by_cases hr : r = 0
  · subst r
    apply (gaussian_tv h).congr
    intro δ
    apply lintegral_congr_ae
    filter_upwards [h.paths.initial] with ω hw
    simp [hw]
  have hr' : 0 < r := pos_of_ne_zero hr
  obtain ⟨M,hM,hm⟩ := gaussian_shifted_pointwise h hr'
  let cost := fun δ : ℝ≥0 => whiteC 1*(ENNReal.ofReal (bracket 2*(δ:ℝ)^(((3:ℝ)-2)/2))*M)^(1/2:ℝ)
  have hc : Tendsto cost (𝓝[>] 0) (𝓝 0) :=
    terminal_tail_cost_zero (by norm_num : 0 < (2:ℝ)) le_rfl hM (whiteC_ne _)
  refine shifted_variation_limit (μ:=μ) h.paths.adapted hr'
    (k:=scaling 2 γ) (γ:=γ) (qs:=Ici 1) (C:=whiteBound γ) ?_ ?_ ?_ cost hc ?_
  · intro δ hδ x
    exact ((gaussian_terminal h (hr'.trans_le (le_add_of_nonneg_right (bot_le : (0:ℝ≥0) ≤ δ)))).2 x).1
  · intro δ hδ
    exact gaussian_density h (hr'.trans_le (le_add_of_nonneg_right (bot_le : (0:ℝ≥0) ≤ δ)))
  · intro δ hδ x
    exact gaussian_before h (lt_add_of_pos_right r hδ) x
  · intro δ hδ hδ1 x
    have hrt : r < r+δ := lt_add_of_pos_right _ hδ
    have he := hm (r+δ) hrt (add_le_add (le_rfl : r ≤ r) hδ1) x
    simpa [shiftedError,cost,NNReal.coe_add] using he

end SHEClosed.Actual
#print axioms SHEClosed.Actual.terminal_tail_cost_zero
#print axioms SHEClosed.Actual.stable_shifted_tv
#print axioms SHEClosed.Actual.gaussian_shifted_tv
