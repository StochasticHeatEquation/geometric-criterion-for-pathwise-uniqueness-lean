import Unified.Laplace30.OneChord

/-! The first-visit increment from one chord and half-height bridge
descent. No lower exponential martingale estimate or exhaustion
threshold enters here. The perturbation can range through [0,1]. -/
open MeasureTheory ProbabilityTheory Filter Set Real SheTheorem
open Unified.Local16 Unified.Local17.Physical
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Laplace30.Coarse

universe u
set_option maxHeartbeats 1600000
variable {α γ L b : ℝ} {T : ℝ≥0} {r : Regularization α}
    {P : Terminal} {f : ℝ → ℝ}


theorem first_visit_one_chord {H C₂ c C : ℝ}
    (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (hH : 0 < H) (hc : 0 < c) (hC : 0 < C) :
    ∃ M b : ℝ, 1 ≤ M ∧ 0 < b ∧
      ∀ r : Regularization α, ∀ P : Terminal, SchemeTerminal.{u} r γ 1 P →
      BridgeHalf.{u} r γ 1 c C →
      ∀ μ ν : State, (∫ y, heatKernel (2*H+4) y ∂μ.toMeasure) ≤ C₂ →
      ν.toMeasure (Icc (-1:ℝ) 1)ᶜ = 0 → mass ν ≤ 1 →
      ∀ ε : ℝ, ε ∈ Icc 0 1 →
      (0 < mass ν → ∀ π₀ : State, IsProbabilityMeasure π₀.toMeasure →
        (mass ν).toNNReal • π₀ = ν → Chord (value P (modified H ε)) μ π₀ M (mass ν)) →
      b * mass ν ≤ delta P (modified H ε) μ ν := by
  let L := exp (-(windowFactor H * (2*C₂)))
  have hL : 0 < L := exp_pos _
  obtain ⟨M,hM,hm⟩ := uniform_threshold (C := 2*C) hg.2 hL
    (coarseRate_pos 1 hc (powerIndex α γ) γ)
  have hMp : 0 < M := zero_lt_one.trans_le hM
  refine ⟨M,L/(2*M),hM,by positivity,?_⟩
  intro r P hs hd μ ν hμ hν hz ε hε chord
  have htest := modified_test hH hε.1
  have ok : RootAux.Admissible α γ := ⟨ha.1,ha.2,hg.1,hg.2⟩
  rcases (mass_nonneg ν).eq_or_lt with heq | hp
  · rw [←heq,mul_zero]
    exact (hs.delta_heat ok zero_lt_one htest μ ν).1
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
  have hl : L ≤ value P (modified H ε) μ :=
    modified_floor hH hε (hs.prob μ) (hs.mean zero_lt_one) hμ
  have hu : value P (modified H ε) (M.toNNReal • π₀) ≤ L/2 :=
    (modified_upper hH hε.1 (hs.prob _)).trans
      ((actual_coarse_upper ha hg zero_le_one hc hC hv hv' hs hd π₀ hprob hint hmom
        measurableSet_ball hj (zero_lt_one.trans_le hlen) zero_lt_one hM).trans
        (hm _ 1 zero_lt_one hlen))
  have h := chord_gap hs zero_lt_one ok htest μ π₀ hM ⟨hp.le,hz⟩ hl hu
    (chord hp π₀ hprob heq)
  rw [heq] at h
  exact h

theorem first_visit_convex {H C₂ c C : ℝ}
    (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (hH : 32 ≤ H) (hc : 0 < c) (hC : 0 < C) :
    ∃ b : ℝ, 0 < b ∧
      ∀ r : Regularization α, ∀ P : Terminal, SchemeTerminal.{u} r γ 1 P →
      BridgeHalf.{u} r γ 1 c C →
      ∀ μ ν : State, (∫ y, heatKernel (2*H+4) y ∂μ.toMeasure) ≤ C₂ →
      ν.toMeasure (Icc (-1:ℝ) 1)ᶜ = 0 → mass ν ≤ 1 →
      ∀ ε : ℝ, ε ∈ Icc 0 1 → StartConvex (value P (modified H ε)) →
      b * mass ν ≤ delta P (modified H ε) μ ν := by
  obtain ⟨M,b,hM,hb,h⟩ := first_visit_one_chord.{u} (C₂ := C₂) ha hg
    (show 0 < H by linarith) hc hC
  refine ⟨b,hb,?_⟩
  intro r P hs hd μ ν hμ hν hz ε hε hconv
  exact h r P hs hd μ ν hμ hν hz ε hε fun hp π₀ _ _ =>
    chord_of_convex hconv μ π₀ hM ⟨hp.le,hz⟩

end Unified.Laplace30.Coarse
