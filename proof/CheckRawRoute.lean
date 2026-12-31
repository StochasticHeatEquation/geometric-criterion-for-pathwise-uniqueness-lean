import Unified.Laplace30.RawStops
import Unified.Laplace30.FirstVisit

/-! Compile-only replay of the R5 endpoint proofs with the unweighted
input. See raw-route.patch for the minimal substitutions. -/
open MeasureTheory ProbabilityTheory Filter Set Real SheTheorem
open Unified.Local16 Unified.Local17.Physical
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Laplace30.Coarse

universe u
set_option maxHeartbeats 900000
local instance : BorelSpace State := Theory15.stateBorel

variable {α γ : ℝ}

theorem raw_coarse_lower {H C₀ : ℝ} (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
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
  letI := m
  letI := ip
  letI := iF
  letI := jF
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


theorem raw_coarse_window {H C₀ B c C : ℝ}
    (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (hH : 32 ≤ H) (hC₀ : 0 ≤ C₀) (hB : 0 ≤ B) (hc : 0 < c) (hC : 0 < C)
    (mesh : Passage22.{u} ha hg) :
    let e := 2/(α-α*γ)
    ∃ b : ℝ, 0 < b ∧ ∀ (r : Regularization α) (T : ℝ≥0), 1 ≤ (T:ℝ) → (T:ℝ) ≤ 2 →
      ∀ P : Terminal, SchemeTerminal.{u} r γ T P → RawIto.{u} r γ T →
      BridgeHalf.{u} r γ T c C → ∀ (μ π₀ : State),
      (∫ y, heatKernel H y ∂μ.toMeasure) ≤ C₀ → IsProbabilityMeasure π₀.toMeasure →
      Integrable (fun y : ℝ => y^2) π₀.toMeasure → (∫ y, y^2 ∂π₀.toMeasure) ≤ B →
      ∀ J : Set ℝ, MeasurableSet J → J ⊆ Icc (-2:ℝ) 2 →
      ∀ η z : ℝ, 0 < η → η ≤ 1 → η ≤ volume.real J → z ∈ Icc (0:ℝ) 1 → r.ξ ≤ η →
      Icc (-(3+Real.sqrt (24*e))) (3+Real.sqrt (24*e)) ⊆ r.D →
      b*z ≤ delta P (windowTest J η) μ (z.toNNReal • π₀) := by
  obtain ⟨D,_,lower⟩ := raw_coarse_lower.{u} ha hg hH hC₀
  have hL := exp_pos (-(D*(1+3+exp ((3:ℝ)^2/H))))
  obtain ⟨b,hb,h⟩ := actual_coarse_increment ha hg hB hc hC hL mesh
  refine ⟨b,hb,?_⟩
  intro r T ht ht' P hs hl hbr μ π₀ hμ hp hi hm J mj hj η z hη hη' hj' hz hξ hD
  exact h r T ht ht' P hs hbr μ π₀ hp hi hm J mj hj η z hη hj' hz
    (lower r T ht ht' P hs hl μ hμ 3 η (by norm_num) hη hη' hξ hD)

theorem raw_first_visit_increment {α γ H C₂ c C : ℝ}
    (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (hH : 32 ≤ H) (hC₂ : 0 ≤ C₂) (hc : 0 < c) (hC : 0 < C)
    (mesh : Passage22.{u} ha hg) :
    let e := 2/(α-α*γ)
    ∃ ε₀ b : ℝ, 0 < ε₀ ∧ 0 < b ∧
      ∀ r : Regularization α, r.ξ ≤ 1 →
      Icc (-(3+Real.sqrt (24*e))) (3+Real.sqrt (24*e)) ⊆ r.D →
      ∀ P : Terminal, SchemeTerminal.{u} r γ 1 P → RawIto.{u} r γ 1 →
      BridgeHalf.{u} r γ 1 c C →
      ∀ μ ν : State, (∫ y, heatKernel (2*H+4) y ∂μ.toMeasure) ≤ C₂ →
      ν.toMeasure (Icc (-1:ℝ) 1)ᶜ = 0 → mass ν ≤ 1 →
      ∀ ε : ℝ, ε ∈ Icc 0 ε₀ → b * mass ν ≤ delta P (modified H ε) μ ν := by
  obtain ⟨D,_,lower⟩ := raw_coarse_lower.{u} ha hg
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
open Unified.Laplace30.Coarse
#check @raw_coarse_lower
#print axioms raw_coarse_lower
#check @raw_coarse_window
#print axioms raw_coarse_window
#check @raw_first_visit_increment
#print axioms raw_first_visit_increment
