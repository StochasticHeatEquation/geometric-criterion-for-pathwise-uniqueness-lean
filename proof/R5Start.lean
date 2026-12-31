import R5Tail
open MeasureTheory SheTheorem Unified Group01.SuccessWeights
open scoped NNReal ENNReal
noncomputable section
namespace RectangleScreen
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {U : Paths.Process Ω} {b r k K L θ : ℝ} {N : ℕ}

open Localized Local16
universe v
set_option maxHeartbeats 900000
theorem start {μ : FiniteMeasure ℝ} (hμ : μ ≠ 0) {q M : ℝ} (hq : 1 < q) (hM : 0 < M) :
    ∃ L₀ c₀ : ℝ, 0 < L₀ ∧ 0 < c₀ ∧ ∀ L ≥ L₀,
      ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
        {U : Paths.Process Ω} {f : Paths.Field Ω} {α γ : ℝ} {d : ClockRoot.Driver P F α}
        {c : SHEClosed.Conditional.Scheme α}, SchemePath d c γ μ U f →
        ∀ {u y : ℝ}, 1 < u → u ≤ 2 → |y| ≤ 1 →
        let X := fun z => heat (U (u-1).toNNReal z) 1 y
        Integrable (fun z => |X z-heat μ u y|^q) P →
        (∫ z, |X z-heat μ u y|^q ∂P) ≤ M →
        ∀ b k, 0 < b → c₀ ≤ P.real (atBox U b k L u y 0) := by
  have hl := low_pos hμ
  have hh := high_pos μ
  let B := max (high μ) ((8*M/low μ)^(q-1)⁻¹)
  have bh : high μ ≤ B := le_max_left ..
  have hb := hh.trans_le bh
  have bq : 8*M/low μ ≤ B^(q-1) := by
    have a := Real.rpow_le_rpow (by positivity : 0 ≤ (8*M/low μ)^(q-1)⁻¹)
      (show (8*M/low μ)^(q-1)⁻¹ ≤ B from le_max_right ..) (by linarith : 0 ≤ q-1)
    rwa [← Real.rpow_mul (by positivity), inv_mul_cancel₀ (by linarith),Real.rpow_one] at a
  refine ⟨4*(1+2*B*high μ)/low μ,low μ/(4*B),by positivity,by positivity,?_⟩
  intro L hL Ω m P ip F fr fc U f α γ d c sol u y hu hu' hy X hi hm b k hp
  have lp := lt_of_lt_of_le (by positivity) hL
  have ad : Adapted F U := by
    cases d with
    | white W => exact sol.data.adapted
    | marked D => exact sol.data.adapted
  obtain ⟨ix,ex⟩ := means sol hu (by norm_num : (0:ℝ)<1) y
  rw [sub_add_cancel] at ex
  obtain ⟨iy,ey⟩ := means sol hu (by norm_num : (0:ℝ)<128) y
  have h := tail hb hq lp X (fun z => heat (U (u-1).toNNReal z) 128 y)
    _ (F.le _ _ (atBox_meas ad hp k L u y 0))
    (fun z x y' => by
      change _ ∈ box L
      simp only [box,Set.mem_setOf_eq,clock,pow_zero,eval_zoom _ zero_lt_one zero_lt_one,
        eval_zoom _ zero_lt_one (by norm_num : (0:ℝ)<128),mul_one,Real.one_rpow,one_mul]
      exact ⟨x,y'⟩)
    (fun _ => integral_nonneg (fun _ => heatKernel_nonneg _ _)) ((upper μ hu.le y).trans bh)
    ix iy hi
  unfold X at h
  rw [ex,ey] at h
  have s : L⁻¹ + 2*B/L*high μ ≤ low μ/4 := by
    rw [← one_div,div_mul_eq_mul_div,← add_div,div_le_iff₀ lp]
    linarith [(div_le_iff₀ hl).mp hL]
  have t : 2/B^(q-1)*M ≤ low μ/4 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith [(div_le_iff₀ hl).mp bq]
  apply (div_le_iff₀ (by positivity : 0 < 4*B)).mpr
  unfold X at hm
  linarith [lower μ hu.le hu' hy,
    mul_le_mul_of_nonneg_left (upper μ (by linarith : 1 ≤ u-1+128) y) (by positivity : 0 ≤ 2*B/L),
    mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2/B^(q-1))]
#print axioms start
end RectangleScreen
