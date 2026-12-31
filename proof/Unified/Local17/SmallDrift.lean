import Unified.Local17.ZeroComparison

/-! A single threshold handles the three weights, including the
endpoint exponents 1/8 and 3/8. The contraction factor is arbitrary. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped Topology ENNReal NNReal

noncomputable section
namespace Unified.Local17.Physical

variable {K : Law} {k b α : ℝ}

theorem small_drift (hb : b ∈ Ioc (0:ℝ) 1) (heat : ∀ μ, heatRead K b μ)
    (gate : survivalGate K k b) (ha : 0 < α) :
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
  have step := cp μ.val 0 (fun s => zero_le) μ.property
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

end Unified.Local17.Physical

#check Unified.Local17.Physical.small_drift
#print axioms Unified.Local17.Physical.small_drift
