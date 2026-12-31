import Mathlib
open MeasureTheory Filter
namespace Group01
variable {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem success_factor {m : MeasurableSpace Ω} (a : ℝ) (W I : Ω → ℝ)
    (hi : Integrable I μ)
    (pos : ∀ᵐ ω ∂μ, W ω ≠ 0 → 0 < (μ[I | m]) ω)
    (hm : StronglyMeasurable[m] (fun ω => a * W ω / (μ[I | m]) ω))
    (hint : Integrable ((fun ω => a * W ω / (μ[I | m]) ω) * I) μ) :
    μ[((fun ω => a * W ω / (μ[I | m]) ω) * I) | m] =ᵐ[μ] a • W := by
  refine (condExp_mul_of_stronglyMeasurable_left hm hint hi).trans ?_
  filter_upwards [pos] with ω hw
  change a * W ω / (μ[I | m]) ω * (μ[I | m]) ω = a * W ω
  by_cases h : W ω = 0
  · simp [h]
  exact div_mul_cancel₀ _ (hw h).ne'

theorem success_tower (m : ℕ → MeasurableSpace Ω) (v : MeasurableSpace Ω)
    (W : ℕ → Ω → ℝ) (a : ℝ) (ha : 0 ≤ a) (i n : ℕ)
    (fil : ∀ j, i ≤ j → j < i+n → v ≤ m j ∧ m j ≤ m₀)
    (step : ∀ j, i ≤ j → j < i+n → μ[W (j+1) | m j] =ᵐ[μ] a • W j) :
    μ[W (i+n) | v] =ᵐ[μ] a^n • μ[W i | v] := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := ih (fun j hj hj' => fil j hj (by omega))
      (fun j hj hj' => step j hj (by omega))
    obtain ⟨hv,hm⟩ := fil (i+n) (by omega) (by omega)
    have s := step (i+n) (by omega) (by omega)
    rw [Nat.add_succ]
    refine (condExp_condExp_of_le (μ := μ) (f := W (i+n+1)) hv hm).symm.trans ?_
    refine (condExp_congr_ae (m := v) s).trans ((condExp_smul a (W (i+n)) v).trans ?_)
    filter_upwards [h] with ω hw
    simp only [Pi.smul_apply, smul_eq_mul] at hw ⊢
    rw [hw, pow_succ]
    ring

theorem success_bound (m : ℕ → MeasurableSpace Ω) (v : MeasurableSpace Ω)
    (hv : v ≤ m₀) (W : ℕ → Ω → ℝ) (a : ℝ) (ha : 0 ≤ a) (i n : ℕ)
    (wi : Integrable (W i) μ) (le : W i ≤ᵐ[μ] fun _ => (1 : ℝ))
    (fil : ∀ j, i ≤ j → j < i+n → v ≤ m j ∧ m j ≤ m₀)
    (step : ∀ j, i ≤ j → j < i+n → μ[W (j+1) | m j] =ᵐ[μ] a • W j) :
    μ[W (i+n) | v] ≤ᵐ[μ] fun _ => a^n := by
  have hb := condExp_mono (m := v) wi (integrable_const (1:ℝ)) le
  rw [condExp_const hv] at hb
  filter_upwards [success_tower (m₀ := m₀) (μ := μ) m v W a ha i n fil step, hb] with ω hw hle
  rw [hw, Pi.smul_apply, smul_eq_mul]
  exact mul_le_of_le_one_right (pow_nonneg ha _) hle

#print axioms success_factor
#print axioms success_tower
#print axioms success_bound
end Group01
