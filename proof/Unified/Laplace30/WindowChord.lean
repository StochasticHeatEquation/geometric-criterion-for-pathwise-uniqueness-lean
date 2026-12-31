import Unified.Laplace30.OneChord
import Unified.Laplace30.MartingaleIto

/-! Coarse lower estimate on the ordinary stopped formula and a
single-chord version of the window estimate. -/
open MeasureTheory ProbabilityTheory Filter Set Real SheTheorem
open Unified.Local16 Unified.Local17.Physical
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Laplace30.Coarse

universe u
set_option maxHeartbeats 900000
local instance : BorelSpace State := Theory15.stateBorel

variable {α γ : ℝ}

theorem coarse_lower_raw {H C₀ : ℝ} (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (hH : 32 ≤ H) (hC : 0 ≤ C₀) :
    let e := 2/(α-α*γ)
    ∃ C : ℝ, 0 < C ∧ ∀ (r : Regularization α) (T : ℝ≥0), 1 ≤ (T:ℝ) → (T:ℝ) ≤ 2 →
      ∀ P : Terminal, SchemeTerminal.{u} r γ T P → RawIto.{u} r γ T →
      ∀ μ : State, (∫ y, heatKernel H y ∂μ.toMeasure) ≤ C₀ →
      ∀ R η : ℝ, 2 ≤ R → 0 < η → η ≤ 1 → r.ξ ≤ η →
      Icc (-(R+Real.sqrt (24*e))) (R+Real.sqrt (24*e)) ⊆ r.D →
      exp (-(C*(1+R+exp (R^2/H)))) ≤ value P (windowTest (Metric.ball 0 R) η) μ := by
  let d := α-α*γ
  let e := 2/d
  have hd : 0 < d := by unfold d; nlinarith [ha.1,hg.2]
  have he : 0 < e := by unfold e; positivity
  have hed : e*(α-α*γ) = 2 := div_mul_cancel₀ _ hd.ne'
  obtain ⟨K,hK,hKe⟩ := choose_weight hd he α
  have hk := zero_lt_one.trans_le hK
  let A := K * Real.sqrt (2*Real.pi*H)*C₀
  let B := 2*e + (2:ℝ)^γ⁻¹*K
  let ρ := Real.sqrt (24*e)
  have hA : 0 ≤ A := by unfold A; positivity
  have hB : 0 < B := by unfold B; positivity
  have hρ : 0 ≤ ρ := Real.sqrt_nonneg _
  refine ⟨A + 2*(1+ρ)*B,by positivity,?_⟩
  intro r T ht ht' P hs hi μ hμ R η hR hη hη' hξη hD
  obtain ⟨Ω,m,Q,ip,F,iF,jF,D,X,a,sol,eq⟩ := hs μ
  let _ := m
  let _ := ip
  let _ := iF
  let _ := jF
  let δ := η^e⁻¹
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ ≤ 1 := Real.rpow_le_one hη.le hη' (by positivity)
  have hδη : δ^e = η := Real.rpow_inv_rpow hη.le he.ne'
  have hR' : 0 < R := by linarith
  have hstop := hi Ω Q F D μ X a sol K e R δ hk he hR' hδ hδ'
  have hend := raw_to_terminal ha hg sol hk he hed hKe hR' hD hξη hδ hδ' hδη ht' hstop
  have hstart := weighted_start hk he hR' hH
    (show 1 ≤ (T:ℝ)+δ by linarith) (by linarith) μ hμ
  have hcharge := (charge_bound (γ := γ) hk he hR' r.positive hξη hδ hδη ht'
    (le_refl T)).2
  let W := 1+R+exp (R^2/H)
  have h1 : 1 ≤ W := by unfold W; linarith [exp_pos (R^2/H)]
  have hw : R + ρ ≤ (1+ρ)*W := by
    have h₂ : R ≤ W := by unfold W; linarith [exp_pos (R^2/H)]
    nlinarith [mul_le_mul_of_nonneg_left h1 hρ]
  have hcost : obs (V K e R ((T:ℝ)+δ)) μ + charge K e R r.ξ γ δ T T ≤
      (A + 2*(1+ρ)*B)*W := by
    calc
      _ ≤ A * exp (R^2/H) + 2*(R+ρ)*B := add_le_add
        (hstart.trans_eq (by unfold A; ring)) hcharge
      _ ≤ A*W + 2*((1+ρ)*W)*B := add_le_add
        (mul_le_mul_of_nonneg_left (by unfold W; linarith) hA)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw (by norm_num)) hB.le)
      _ = _ := by ring
  have hm := ((scheme_data sol).adapted T).mono (F.le T) le_rfl
  have hf := window_test (J := Metric.ball 0 R) measurableSet_ball hη
  have hv := profile_test (e := e) (R := R) hk hδ
  refine (exp_le_exp.mpr (neg_le_neg hcost)).trans (hend.trans ?_)
  rw [value,eq,integral_map hm.aemeasurable (show Measurable (payoff (windowTest (Metric.ball 0 R) η)) from hf.obs_meas.neg.exp).aestronglyMeasurable]
  refine integral_mono ((hv.payoff_int _).comp_aemeasurable hm.aemeasurable)
    ((hf.payoff_int _).comp_aemeasurable hm.aemeasurable) ?_
  intro ω
  exact exp_le_exp.mpr (neg_le_neg
    (integral_mono (hf.int _) (hv.int _) (terminal_cover hδ hη hK hδη R)))



theorem window_single_chord {H C₀ B c C : ℝ}
    (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (hH : 32 ≤ H) (hC₀ : 0 ≤ C₀) (hB : 0 ≤ B) (hc : 0 < c) (hC : 0 < C) :
    let e := 2/(α-α*γ)
    ∃ M b : ℝ, 1 ≤ M ∧ 0 < b ∧
      ∀ (r : Regularization α) (T : ℝ≥0), 1 ≤ (T:ℝ) → (T:ℝ) ≤ 2 →
      ∀ P : Terminal, SchemeTerminal.{u} r γ T P → RawIto.{u} r γ T →
      BridgeHalf.{u} r γ T c C → ∀ (μ π₀ : State),
      (∫ y, heatKernel H y ∂μ.toMeasure) ≤ C₀ → IsProbabilityMeasure π₀.toMeasure →
      Integrable (fun y : ℝ => y^2) π₀.toMeasure → (∫ y, y^2 ∂π₀.toMeasure) ≤ B →
      ∀ J : Set ℝ, MeasurableSet J → J ⊆ Icc (-2:ℝ) 2 →
      ∀ η z : ℝ, 0 < η → η ≤ 1 → η ≤ volume.real J → z ∈ Icc (0:ℝ) 1 → r.ξ ≤ η →
      Icc (-(3+Real.sqrt (24*e))) (3+Real.sqrt (24*e)) ⊆ r.D →
      Chord (value P (windowTest J η)) μ π₀ M z →
      b*z ≤ delta P (windowTest J η) μ (z.toNNReal • π₀) := by
  obtain ⟨D,_,lower⟩ := coarse_lower_raw.{u} ha hg hH hC₀
  let L := exp (-(D*(1+3+exp ((3:ℝ)^2/H))))
  have hL : 0 < L := exp_pos _
  obtain ⟨M,hM,hm⟩ := uniform_threshold (C := 2*C) hg.2 hL
    (coarseRate_pos B hc (powerIndex α γ) γ)
  have hMp := zero_lt_one.trans_le hM
  refine ⟨M,L/(2*M),hM,by positivity,?_⟩
  intro r T ht ht' P hs hl hbr μ π₀ hμ hp hi h2 J mj hj η z hη hη' hj' hz hξ hD chord
  have ht0 : 0 < T := NNReal.coe_pos.mp (zero_lt_one.trans_le ht)
  have low : L ≤ value P (windowTest J η) μ :=
    (lower r T ht ht' P hs hl μ hμ 3 η (by norm_num) hη hη' hξ hD).trans
      (value_mono_window hs.prob mj hj hη μ)
  have up : value P (windowTest J η) (M.toNNReal • π₀) ≤ L/2 :=
    (actual_coarse_upper ha hg hB hc hC ht ht' hs hbr π₀ hp hi h2 mj hj
      (hη.trans_le hj') hη hM).trans (hm _ _ hη hj')
  exact chord_gap hs ht0 ⟨ha.1,ha.2,hg.1,hg.2⟩ (window_test mj hη)
    μ π₀ hM hz low up chord

end Unified.Laplace30.Coarse
