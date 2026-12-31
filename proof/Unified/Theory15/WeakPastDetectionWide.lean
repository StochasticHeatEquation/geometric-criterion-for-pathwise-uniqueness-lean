import G10Drift.Actual
import Unified.Theory15.WeakPastDetectionGrowth

/-! Uniform weight transfer at the actual transition family. Retain
the explicit iteration constant so it precedes both real exponents.
Use only a single-state drift here, with no ordered survival estimate. -/
open MeasureTheory Filter Set SheTheorem
open ProbabilityTheory hiding moment moment_zero
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local17.Physical
open SHEUnified.Group10Drift
universe v
variable {K : Law} {α γ b k ρ q J C D l m : ℝ} {Φ : FM → ℝ}

theorem boundary_ratio_with_constant {R : ℝ → FM → ℝ} {W : FM → ℝ}
    (hb : b ∈ Ioo (0:ℝ) 1) (hp : 0 ≤ ρ)
    (hq : 0 ≤ q) (less : q < b^ρ) (hc : 0 ≤ C)
    (nw : ∀ μ, 0 ≤ W μ)
    (short : ∀ s ∈ Icc b 1, ∀ μ, R s μ ≤ C * W μ)
    (step : ∀ s ∈ Ioc (0:ℝ) 1, ∀ μ, R (s*b) μ ≤ q * R s μ + J * s^ρ * W μ) :
    let A := max (C / b^ρ) (J / (b^ρ-q))
    0 ≤ A ∧ ∀ s ∈ Ioc (0:ℝ) 1, ∀ μ, R s μ ≤ A * s^ρ * W μ := by
  let A := max (C / b^ρ) (J / (b^ρ - q))
  have pos : 0 < b^ρ := Real.rpow_pos_of_pos hb.1 _
  have bound : C ≤ A*b^ρ := (div_le_iff₀ pos).mp (le_max_left _ _)
  have ha : 0 ≤ A := (div_nonneg hc pos.le).trans (le_max_left _ _)
  have inc : q*A + J ≤ A*b^ρ := by
    have sub : J ≤ A * (b^ρ-q) :=
      (div_le_iff₀ (sub_pos.mpr less)).mp (le_max_right _ _)
    nlinarith
  have run (n : ℕ) : ∀ s ∈ Ioc (0:ℝ) 1, b^n ≤ s → ∀ μ, R s μ ≤ A * s^ρ * W μ := by
    induction n with
    | zero =>
      intro s hs le μ
      rw [pow_zero] at le
      have big := hb.2.le.trans le
      exact (short s ⟨big,hs.2⟩ μ).trans (mul_le_mul_of_nonneg_right
        (bound.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hb.1.le big hp) ha)) (nw μ))
    | succ n ih =>
      intro s hs le μ
      rcases le_total b s with big|small
      · exact (short s ⟨big,hs.2⟩ μ).trans (mul_le_mul_of_nonneg_right
          (bound.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hb.1.le big hp) ha)) (nw μ))
      let t := s/b
      have ht : t ∈ Ioc (0:ℝ) 1 := ⟨div_pos hs.1 hb.1,(div_le_one hb.1).mpr small⟩
      have eq : s = t*b := (div_mul_cancel₀ s hb.1.ne').symm
      have low : b^n ≤ t := (le_div_iff₀ hb.1).mpr (by rwa [← pow_succ])
      rw [eq,Real.mul_rpow ht.1.le hb.1.le]
      refine (step t ht μ).trans ?_
      calc
        _ ≤ q * (A * t^ρ * W μ) + J * t^ρ * W μ :=
          add_le_add (mul_le_mul_of_nonneg_left (ih t ht low μ) hq) le_rfl
        _ = (q*A + J) * t^ρ * W μ := by ring
        _ ≤ (A*b^ρ) * t^ρ * W μ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right inc (Real.rpow_nonneg ht.1.le _)) (nw μ)
        _ = _ := by ring
  refine ⟨ha,fun s hs μ => ?_⟩
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hs.1 hb.2
  exact run n s hs hn.le μ

theorem boundary_weight_nonneg (D l m : ℝ) (ν : FM) : 0 ≤ W D l m ν :=
  SHEUnified.Group12.Drift.weight_nn (tail_nonneg ν D) (tail_nonneg ν 1) _ _

theorem boundary_weight_measurable (hd : 0 < D) (l m : ℝ) : Measurable (W D l m) := by
  have z := moment_meas zero_lt_one
  have y := moment_meas hd
  unfold W SHEUnified.Group12.Drift.weight
  fun_prop

set_option maxHeartbeats 2400000 in
/-- All real exponents simultaneously, with no requirement that the
width-dependent drift ratio be the ratio used for extraction. -/
theorem actual_boundary_wide_transfer (actual : actualLaw.{v} K α γ)
    (hp : ρ ∈ Icc (0:ℝ) (1/2))
    (mf : Measurable Φ) (dom : ∀ μ, 0 ≤ Φ μ ∧ Φ μ ≤ wide μ)
    (low : positiveBoxes Φ)
    (eig : ∀ s ∈ Ioc (0:ℝ) 1, ∀ μ, readQ K focus (powerIndex α γ) s Φ μ = s^ρ * Φ μ)
    (hd : 128 ≤ D) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ l ∈ Icc (1/8:ℝ) (3/4), ∀ m ∈ Icc (6:ℝ) 12,
      ∀ s ∈ Ioc (0:ℝ) 1, ∀ μ, readQ K focus (powerIndex α γ) s (W D l m) μ ≤
        A * s^ρ * (wide μ + W D l m μ) := by
  let k := powerIndex α γ
  obtain ⟨⟨t,ht,steps⟩,_⟩ := actual_for_width actual hd
  have tp : t ∈ Ioc (0:ℝ) 1 := ⟨ht.1,ht.2.le⟩
  obtain ⟨L,C,hl,hc,uniform⟩ := steps t ⟨ht.1,le_rfl⟩
  obtain ⟨a,ha,inside⟩ := low L hl
  let J := C/a
  let q := t^(3/2:ℝ)
  have hq : 0 ≤ q := Real.rpow_nonneg ht.1.le _
  have less : q < t^ρ :=
    Real.rpow_lt_rpow_of_exponent_gt ht.1 ht.2 (by linarith [hp.2] : ρ < 3/2)
  have hj : 0 ≤ J := div_nonneg hc ha.le
  have loss (ν : FM) : (region L).indicator (fun _ => C) ν ≤ J*Φ ν := by
    by_cases h : ν ∈ region L
    · rw [indicator_of_mem h]
      exact (div_mul_cancel₀ C ha.ne').symm.le.trans
        (mul_le_mul_of_nonneg_left (inside ν h) hj)
    rw [indicator_of_notMem h]
    exact mul_nonneg hj (dom ν).1
  obtain ⟨starts,unit,_⟩ := actual_states actual
  let _ : ∀ t, IsMarkovKernel (K t) := atStart.markov starts
  have sem (t s : ℝ≥0) : K s ∘ₖ K t = K (t+s) := by
    ext μ E he
    rw [Kernel.comp_apply,(unit μ).2.1 t s]
  have sl := scale_law (actual_scaling actual) sem
  let A := max (C / t^ρ) (J / (t^ρ-q))
  have ha' : 0 ≤ A := (div_nonneg hc (Real.rpow_nonneg ht.1.le _)).trans (le_max_left _ _)
  refine ⟨A,ha',?_⟩
  intro l hl' m hm
  obtain ⟨iw,short,drift⟩ := uniform l hl' m hm
  let R := fun s => act (full K k s) (W D l m)
  let U := fun μ => wide μ + W D l m μ
  have mw := boundary_weight_measurable (show 0 < D by linarith) l m
  have nw : ∀ μ, 0 ≤ U μ := fun μ =>
    add_nonneg (boundary_wide_nonneg μ) (boundary_weight_nonneg _ _ _ _)
  have near (s : ℝ) (hs : s ∈ Icc t 1) (μ : FM) : R s μ ≤ C * U μ :=
    (short s hs μ).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (boundary_wide_nonneg μ)) hc)
  have split (ν : FM) : act (full K k t) (W D l m) ν ≤ q * W D l m ν + J * Φ ν :=
    (drift ν).trans (add_le_add le_rfl (loss ν))
  have step (s : ℝ) (hs : s ∈ Ioc (0:ℝ) 1) (μ : FM) :
      R (s*t) μ ≤ q * R s μ + J * s^ρ * U μ := by
    have st : s*t ∈ Ioc (0:ℝ) 1 := ⟨mul_pos hs.1 tp.1,
      (mul_le_of_le_one_right hs.1.le tp.2).trans hs.2⟩
    let Q := full K k s μ
    have i : Integrable (W D l m) ((full K k t ∘ₖ full K k s) μ) := by
      rw [sl s hs t tp]
      exact iw _ st μ
    have iv := wide_integrable hs.1 μ ((starts μ).heat s hs) k
    have ip : Integrable Φ Q := iv.mono_nonneg mf.aestronglyMeasurable
      (ae_of_all _ fun ν => (dom ν).1) (ae_of_all _ fun ν => (dom ν).2)
    have it := iw s hs μ
    have h : act (full K k s) (act (full K k t) (W D l m)) μ ≤
        ∫ ν, q*W D l m ν + J*Φ ν ∂Q :=
      integral_mono i.integral_comp ((it.const_mul q).add (ip.const_mul J)) split
    rw [integral_add (it.const_mul q) (ip.const_mul J),integral_const_mul,
      integral_const_mul] at h
    change _ ≤ q * R s μ + J * act (full K k s) Φ μ at h
    rw [full_read mf,eig s hs,← mul_assoc J] at h
    unfold R
    rw [← sl s hs t tp]
    refine (Kernel.integral_comp i).le.trans (h.trans ?_)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      ((dom μ).2.trans (le_add_of_nonneg_right (boundary_weight_nonneg D l m μ)))
      (mul_nonneg hj (Real.rpow_nonneg hs.1.le _)))
  intro s hs μ
  rw [← full_read mw]
  exact (boundary_ratio_with_constant ht hp.1 hq less hc nw near step).2 s hs μ

theorem actual_boundary_five_weights (actual : actualLaw.{v} K α γ)
    (hp : ρ ∈ Icc (0:ℝ) (1/2))
    (mf : Measurable Φ) (dom : ∀ μ, 0 ≤ Φ μ ∧ Φ μ ≤ wide μ)
    (low : positiveBoxes Φ)
    (eig : ∀ s ∈ Ioc (0:ℝ) 1, ∀ μ, readQ K focus (powerIndex α γ) s Φ μ = s^ρ * Φ μ) :
    ∃ A : ℝ, CriticalGeometry.fiveWeights K (powerIndex α γ) ρ A := by
  apply SHEUnified.K4.spectral_five_weights
  intro D hd l h₁ h₂
  obtain ⟨A,_,bound⟩ := actual_boundary_wide_transfer actual hp mf dom low eig hd
  exact ⟨A,fun s hs us μ => bound l ⟨h₁,h₂⟩ 8 ⟨by norm_num,by norm_num⟩ s ⟨hs,us⟩ μ⟩

end Unified.Local17.Physical
end

#check @Unified.Local17.Physical.boundary_ratio_with_constant
#print axioms Unified.Local17.Physical.boundary_ratio_with_constant
#check @Unified.Local17.Physical.boundary_weight_nonneg
#print axioms Unified.Local17.Physical.boundary_weight_nonneg
#check @Unified.Local17.Physical.boundary_weight_measurable
#print axioms Unified.Local17.Physical.boundary_weight_measurable
#check @Unified.Local17.Physical.actual_boundary_wide_transfer
#print axioms Unified.Local17.Physical.actual_boundary_wide_transfer
#check @Unified.Local17.Physical.actual_boundary_five_weights
#print axioms Unified.Local17.Physical.actual_boundary_five_weights
