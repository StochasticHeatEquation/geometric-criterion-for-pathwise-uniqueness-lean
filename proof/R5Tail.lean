import R5Means
open MeasureTheory SheTheorem Unified Group01.SuccessWeights
open scoped NNReal ENNReal
noncomputable section
namespace RectangleScreen
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {U : Paths.Process Ω} {b r k K L θ : ℝ} {N : ℕ}

variable {B H q M a : ℝ}
set_option maxHeartbeats 600000
theorem tail (hB : 0 < B) (hq : 1 < q) (hL : 0 < L)
    (X Y : Ω → ℝ) (S : Set Ω) (hs : MeasurableSet S)
    (hin : ∀ z, L⁻¹ ≤ X z → Y z ≤ L → z ∈ S)
    (hy : ∀ z, 0 ≤ Y z) (ha : a ≤ B)
    (hx : Integrable X P) (hyi : Integrable Y P)
    (hi : Integrable (fun z => |X z-a|^q) P) :
    (∫ z, X z ∂P) ≤ L⁻¹ + (2*B) * P.real S +
      (2*B/L) * (∫ z, Y z ∂P) + (2/B^(q-1)) * (∫ z, |X z-a|^q ∂P) := by
  let I := S.indicator (fun _ => (1:ℝ))
  have hiI : Integrable I P := (integrable_const _).indicator hs
  have a₁ := (integrable_const (μ:=P) L⁻¹).add (hiI.const_mul (2*B))
  have a₂ := a₁.add (hyi.const_mul (2*B/L))
  have a₃ := a₂.add (hi.const_mul (2/B^(q-1)))
  have e := integral_mono hx a₃ (fun z => by
    simp only [Pi.add_apply]
    have i0 : 0 ≤ I z := Set.indicator_nonneg (fun _ _ => zero_le_one) _
    have y0 := hy z
    by_cases big : 2*B ≤ X z
    · have u : B ≤ |X z-a| := (show B ≤ X z-a by linarith).trans (le_abs_self _)
      have v : X z ≤ 2 * |X z-a| := by linarith [le_abs_self (X z-a)]
      apply le_add_of_nonneg_of_le (by positivity)
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      calc
        _ ≤ (2*|X z-a|)*|X z-a|^(q-1) := mul_le_mul v
          (Real.rpow_le_rpow hB.le u (by linarith)) (by positivity) (by positivity)
        _ = _ := by
          rw [mul_assoc]
          nth_rw 1 [← Real.rpow_one |X z-a|]
          rw [← Real.rpow_add (hB.trans_le u),show (1:ℝ)+(q-1)=q by ring]
    apply le_add_of_le_of_nonneg _ (by positivity)
    by_cases y : Y z ≤ L
    · apply le_add_of_le_of_nonneg _ (by positivity)
      by_cases x : L⁻¹ ≤ X z
      · rw [show I z = 1 from Set.indicator_of_mem (hin z x y) _,mul_one]
        linarith [inv_pos.mpr hL]
      exact le_add_of_le_of_nonneg (le_of_not_ge x) (by positivity)
    apply le_add_of_nonneg_of_le (by positivity)
    rw [div_mul_eq_mul_div,le_div_iff₀ hL]
    exact mul_le_mul (le_of_not_ge big) (le_of_not_ge y) hL.le (by positivity))
  simp only [Pi.add_apply] at e
  change Integrable (fun z => L⁻¹ + 2*B*I z) P at a₁
  change Integrable (fun z => L⁻¹ + 2*B*I z + 2*B/L*Y z) P at a₂
  rw [integral_add a₂ (hi.const_mul _),integral_add a₁ (hyi.const_mul _),
    integral_add (integrable_const _) (hiI.const_mul _),integral_const,probReal_univ,one_smul,
    integral_const_mul,integral_const_mul,integral_const_mul] at e
  simpa [I, integral_indicator hs] using e
#print axioms tail
end RectangleScreen
