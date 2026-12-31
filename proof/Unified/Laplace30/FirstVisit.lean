import Unified.Laplace30.FirstPerturb

/-! Original finite λ and ν, including ν = 0. Thresholds and constants
are independent of both initial states and of ε. The assumptions
left here are the ordinary stopped Itô identity, half-level descent
and mesh convergence. -/
open MeasureTheory ProbabilityTheory Filter Set Real SheTheorem
open Unified.Local16 Unified.Local17.Physical
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Laplace30.Coarse

universe u
set_option maxHeartbeats 900000
local instance : BorelSpace State := Theory15.stateBorel

theorem modified_first_visit_increment {α γ H C₂ c C : ℝ}
    (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (hH : 32 ≤ H) (hC₂ : 0 ≤ C₂) (hc : 0 < c) (hC : 0 < C)
    (mesh : Passage22.{u} ha hg) :
    let e := 2/(α-α*γ)
    ∃ ε₀ b : ℝ, 0 < ε₀ ∧ 0 < b ∧
      ∀ r : Regularization α, r.ξ ≤ 1 →
      Icc (-(3+Real.sqrt (24*e))) (3+Real.sqrt (24*e)) ⊆ r.D →
      ∀ P : Terminal, SchemeTerminal.{u} r γ 1 P → LocalizedIto.{u} r γ 1 →
      BridgeHalf.{u} r γ 1 c C →
      ∀ μ ν : State, (∫ y, heatKernel (2*H+4) y ∂μ.toMeasure) ≤ C₂ →
      ν.toMeasure (Icc (-1:ℝ) 1)ᶜ = 0 → mass ν ≤ 1 →
      ∀ ε : ℝ, ε ∈ Icc 0 ε₀ → b * mass ν ≤ delta P (modified H ε) μ ν := by
  obtain ⟨D,_,lower⟩ := actual_coarse_lower.{u} ha hg
    (show 32 ≤ 2*H+4 by linarith) hC₂
  let L := exp (-(D*(1+3+exp ((3:ℝ)^2/(2*H+4)))))
  have hL : 0 < L := exp_pos _
  obtain ⟨b,hb,Hgap⟩ := difference_from_two_sides (C := 2*C) hg.2 (half_pos hL)
    (coarseRate_pos 1 hc (powerIndex α γ) γ)
  refine ⟨L/(4*(1+C₂)),b,by positivity,hb,?_⟩
  intro r hξ hD P hs hi hd μ ν hμ hν hz ε hε
  have hH' : 0 < H := by linarith
  have htest := modified_test hH' hε.1
  obtain ⟨R,hw,hcut⟩ := mesh 1 zero_lt_one r P hs
  obtain ⟨hconv,_,hdec⟩ :=
    Mesh.actual_order zero_lt_one hs.prob (hs.mean zero_lt_one) hw hcut htest
  rcases (mass_nonneg ν).eq_or_lt with heq | hp
  · rw [←heq,mul_zero]
    apply sub_nonneg.mpr
    apply hdec
    rw [FiniteMeasure.toMeasure_add]
    exact Measure.le_add_right le_rfl
  obtain ⟨π₀,hprob,hint,hmom,heq⟩ := normalized_increment hν hp
  have hv : 1 ≤ ((1 : ℝ≥0) : ℝ) := le_rfl
  have hv' : ((1 : ℝ≥0) : ℝ) ≤ 2 := by norm_num
  have hj : Metric.ball (0:ℝ) 1 ⊆ Icc (-2:ℝ) 2 := by
    intro x hx
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt] at hx
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hlen : 1 ≤ volume.real (Metric.ball (0:ℝ) 1) := by
    rw [Real.volume_real_ball zero_le_one]
    norm_num
  have h₁ : L ≤ value P windowOne μ :=
    (lower r 1 hv hv' P hs hi μ hμ 3 1 (by norm_num) zero_lt_one le_rfl hξ hD).trans
      (value_mono_window hs.prob measurableSet_ball hj zero_lt_one μ)
  have h₂ : ε * (2*C₂) ≤ L/2 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 4*(1+C₂))).mp hε.2
    nlinarith [hε.1]
  have hl : L/2 ≤ value P (modified H ε) μ := by
    have hh : OrdinaryMean P 1 := hs.mean zero_lt_one
    exact (show L/2 ≤ value P windowOne μ - ε * (2*C₂) by linarith).trans
      (modified_lower hH' hε.1 (hs.prob μ) hh hμ)
  have h := Hgap _ hconv hdec μ π₀ _ 1 (mass ν) zero_lt_one hlen ⟨hp.le,hz⟩ hl
    (fun A hA => (modified_upper hH' hε.1 (hs.prob _)).trans
      (actual_coarse_upper ha hg zero_le_one hc hC hv hv' hs hd π₀ hprob hint hmom
        measurableSet_ball hj (zero_lt_one.trans_le hlen) zero_lt_one hA))
  rw [heq] at h
  exact h

end Unified.Laplace30.Coarse
