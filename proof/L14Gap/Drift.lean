import L14Gap.Zero

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped Topology ENNReal NNReal
open Unified.Local17 Unified.Local17.Physical
open SHEUnified.Group12
namespace SHEUnified.L14Gap
variable {K : Law} {k b α γ : ℝ}

theorem small_drift_zero (hb : b ∈ Ioc (0:ℝ) 1) (heat : ∀ μ, heatRead K b μ)
    (gate : zeroGate K k b) (ha : 0 < α) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ μ : State, Y μ ≤ τ → ∀ u ∈ Icc (1/8:ℝ) (3/8),
      ∀ m : ℕ, m ≤ 12 → act (transition K k b) (weight Y Z u m) μ ≤ α * weight Y Z u m μ := by
  let B := b ^ (-k) * Real.sqrt 128
  have bp : 0 < B := mul_pos (Real.rpow_pos_of_pos hb.1 _) (by positivity)
  let ε := α / 2^12
  have ep : 0 < ε := by unfold ε; positivity
  let η := (ε/2)/(1+B+2)
  have hp : 0 < η := by unfold η; positivity
  obtain ⟨C,hc,cp⟩ := gate η hp
  let L := 2*(1+B+1+C)
  have lp : 0 < L := by unfold L; positivity
  let a := (ε/2)/L
  have ap : 0 < a := by unfold a; positivity
  refine ⟨min (a^8) (1/Real.sqrt 128),by positivity,?_⟩
  intro μ small u hu m hm
  have y := yp μ
  have z := zn μ
  have step := cp μ
  have mw := measurable_weight my mz u m
  have nw (ν : FM) : 0 ≤ restoreZero 0 (weight Y Z u m) ν := by
    by_cases h : ν = 0
    · rw [h,restoreZero_zero]
    exact (weight_pos yp zn u m ⟨ν,h⟩).le.trans_eq (restoreZero_val _ ⟨ν,h⟩).symm
  have dom (ν : FM) : restoreZero 0 (weight Y Z u m) ν ≤ moment ν 128 ^ u := by
    by_cases h : ν = 0
    · rw [h,restoreZero_zero]
      exact Real.rpow_nonneg (tail_nonneg _ _) _
    exact (restoreZero_val _ ⟨ν,h⟩).trans_le (weight_le yp zn u m ⟨ν,h⟩)
  have q := zero_comparison hb heat hp μ step hu (restore_meas mw) nw dom
  rw [read_act mw] at q
  have d : Y μ ^ (1/8:ℝ) ≤ a := by
    have h := Real.rpow_le_rpow y.le (le_min_iff.mp small).1 (by norm_num : (0:ℝ) ≤ 1/8)
    rw [← Real.rpow_natCast_mul ap.le,show (↑(8:ℕ):ℝ)*(1/8)=1 by norm_num,Real.rpow_one] at h
    exact h
  have coef : η*(1+B+2)+L*Y μ^(1/8:ℝ) ≤ ε := by
    have e : η*(1+B+2) = ε/2 := div_mul_cancel₀ _ (by positivity)
    have r : L * a = ε/2 := mul_div_cancel₀ _ lp.ne'
    linarith [mul_le_mul_of_nonneg_left d lp.le]
  have zu := (narrow_le μ).trans ((le_div_iff₀' (by positivity : 0 < Real.sqrt 128)).mp
    (le_min_iff.mp small).2)
  have den : (1+Z μ)^m ≤ 2^12 :=
    (pow_le_pow_left₀ (by positivity) (by linarith : 1+Z μ ≤ 2) m).trans
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hm)
  refine q.trans ((mul_le_mul_of_nonneg_right coef (by positivity : 0 ≤ Y μ ^ u)).trans ?_)
  unfold ε weight
  rw [div_mul_eq_mul_div,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (by positivity) (by positivity) den) ha.le

theorem bounded_drift_zero {K : Law} {k b L α : ℝ}
    (hb : b ∈ Ioo (0:ℝ) (1/16)) (heat : ∀ μ, heatRead K b μ)
    (gate : zeroGate K k b) (hl : 0 < L) (ha : 0 < α) :
    ∃ M : ℝ, 0 < M ∧ ∀ μ ∉ box Y Z M, Z μ ≤ L → ∀ u ∈ Icc (1/8:ℝ) (3/8),
      ∀ m : ℕ, m ≤ 12 → act (transition K k b) (weight Y Z u m) μ ≤ α * weight Y Z u m μ := by
  have bc : b ∈ Ioc (0:ℝ) 1 := ⟨hb.1,by linarith [hb.2]⟩
  obtain ⟨τ,ht,tiny⟩ := small_drift_zero bc heat gate ha
  let η := min 1 (α/(1+L)^12/2)
  have ep : 0 < η := by unfold η; positivity
  have e : η ∈ Ioc (0:ℝ) 1 := ⟨ep,min_le_left _ _⟩
  have small : 2*η ≤ α/(1+L)^12 := by
    linarith [show η ≤ α/(1+L)^12/2 from min_le_right _ _]
  let D := b^(-k)
  have dp : 0 < D := Real.rpow_pos_of_pos hb.1 _
  let δ := η^8/2/D
  have hp : 0 < δ := by unfold δ; positivity
  have hw : 1+127*b ∈ Ioc (0:ℝ) 64 := ⟨by linarith [hb.1],by linarith [hb.2]⟩
  obtain ⟨C,hc,price⟩ := moment_margin hp hw
  obtain ⟨M,hm,ratio⟩ := ratio_box ht hl (by positivity : 0 < δ/C)
  refine ⟨M,hm,fun μ out z => ?_⟩
  rcases le_total (Y μ) τ with y|y
  · exact tiny μ y
  refine drift_of_mean hb.1 heat hl ha e small μ z ?_
  have t : C * Z μ ≤ δ * Y μ := by
    have r := ratio μ out y z
    rw [div_mul_eq_mul_div] at r
    exact (le_div_iff₀' hc).mp r
  have a := (price μ).trans (add_le_add le_rfl t)
  refine (mul_le_mul_of_nonneg_left a dp.le).trans_eq ?_
  have eq : D*δ = η^8/2 := mul_div_cancel₀ _ dp.ne'
  rw [mul_add,← mul_assoc,eq]
  ring

open SHEUnified.Group12.Ratio
theorem unconditional_off (actual : actualLaw.{0} K α γ) (hb : b ∈ Ioc (0:ℝ) (1/1024)) :
    ∃ M : ℝ, 0 < M ∧ ∀ μ ∉ region M,
      act (full K (powerIndex α γ) b) wide μ ≤ b^(3/2:ℝ) * wide μ := by
  let k := powerIndex α γ
  obtain ⟨starts,unit,_⟩ := actual_states actual
  letI : ∀ t, IsMarkovKernel (K t) := atStart.markov starts
  have h : b ∈ Ioo (0:ℝ) (1/16) := ⟨hb.1,by linarith [hb.2]⟩
  have bi : b ∈ Ioo (0:ℝ) 1 := ⟨hb.1,by linarith [hb.2]⟩
  have heat (μ : FM) := (starts μ).heat b ⟨hb.1,bi.2.le⟩
  have gate := actual_zero_gate actual bi
  obtain ⟨_,_,tail⟩ := actual_tail26 actual
  obtain ⟨R,hr,big⟩ := large_drift bi heat (critical_scale hb (power_half actual)) (tail b bi)
  obtain ⟨M,hm,small⟩ := bounded_drift_zero h heat gate hr (Real.rpow_pos_of_pos hb.1 (3/2:ℝ))
  refine ⟨M,hm,fun μ out => ?_⟩
  have mv : Measurable V := measurable_weight my mz (1/4) 8
  by_cases z : μ = 0
  · rw [← restore_V,full_restored hb.1 (heat 0) mv,z]
    simp
  by_cases low : moment μ 1 ≤ R
  · let x : State := ⟨μ,z⟩
    have no : x ∉ box Y Z M := fun hx => out ⟨hx.2,hx.1⟩
    change act (full K k b) wide x.val ≤ b^(3/2:ℝ) * wide x.val
    rw [← restore_V,full_restored hb.1 (heat 0) mv,
      restoreZero_val,restoreZero_val]
    exact small x no low (1/4) ⟨by norm_num,by norm_num⟩ 8 (by norm_num)
  · have a := big μ (lt_of_not_ge low) (1/4) ⟨by norm_num,by norm_num⟩ 8 ⟨le_rfl,by norm_num⟩
    have e : rawWeight (1/4) 8 = wide :=
      (raw_restore (by norm_num : (0:ℝ) < 1/4) 8).symm.trans restore_V
    rw [e,Real.sqrt_eq_rpow] at a
    rw [full_read wide_m,show (3/2:ℝ) = 1+1/2 by norm_num,Real.rpow_add hb.1,Real.rpow_one]
    exact a

end SHEUnified.L14Gap
end
#print axioms SHEUnified.L14Gap.unconditional_off
#print axioms SHEUnified.L14Gap.bounded_drift_zero
