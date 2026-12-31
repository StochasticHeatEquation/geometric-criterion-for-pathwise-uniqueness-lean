import Unified.Local16.BiasProfileActual

open MeasureTheory ProbabilityTheory Set Filter Topology Unified Real
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local16
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] {X Y : Paths.Process Ω} {J : ℕ}

def profileConstant (C : ℝ) : ℝ≥0∞ := ENNReal.ofReal 8*(ENNReal.ofReal C+gaussFourth)
theorem profileConstant_finite (C : ℝ) : profileConstant C ≠ ∞ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,gaussFourth_finite⟩)

theorem profile_moment_sq {C : ℝ} (hC : 0 ≤ C)
    (hx : Adapted F X) (hy : Adapted F Y) (ordP : ∀ᵐ w ∂P, ∀ r, (Y r w : Measure ℝ) ≤ (X r w : Measure ℝ))
    (ac : Q ≪ P) (heat : NormalizedHeatInput Q F X Y)
    (pos : ∀ᵐ w ∂Q, ∀ t ≤ 2, 0 < massDifference X Y w t)
    (ini : ∀ᵐ w ∂Q, normalized X Y 0 fourthTest w ≤ ENNReal.ofReal (C*(prefixScale J : ℝ)^2))
    {i : ℕ} (hi : i ≤ J) :
    MemLp (profileMoment X Y J i) 2 Q ∧
      (∫ w, (profileMoment X Y J i w)^2 ∂Q) ≤ (profileConstant C).toReal ∧
      (∀ᵐ w ∂Q, normalized X Y (prefixTime J i) squareTest w ≠ ∞) := by
  let t := prefixTime J i
  let s : ℝ := prefixScale i
  let p := profileMoment X Y J i
  have ps : 0 < s := by exact_mod_cast prefixScale_pos i
  have ms : Measurable (normalized X Y t squareTest) :=
    (normalized_meas_actual hx hy ordP t (f := squareTest) (by unfold squareTest; fun_prop)).mono (F.le _) le_rfl
  have mfour : Measurable (normalized X Y t fourthTest) :=
    (normalized_meas_actual hx hy ordP t (f := fourthTest) (by unfold fourthTest; fun_prop)).mono (F.le _) le_rfl
  have mp : Measurable p := ms.ennreal_toReal.div_const s
  have ord := ordP.filter_mono ac.ae_le
  have hj := actual_profile_fourth hC heat ord pos ini hi
  have htop : (∫⁻ w, normalized X Y t fourthTest w ∂Q) ≠ ∞ :=
    (lt_of_le_of_lt hj (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (profileConstant_finite C)) ENNReal.ofReal_lt_top)).ne
  have hfin : ∀ᵐ w ∂Q, normalized X Y t squareTest w ≠ ∞ := by
    filter_upwards [ae_lt_top' mfour.aemeasurable htop,ord,pos] with w hw ho hp
    letI := gapProbability_prob (ho t) (hp t ((prefixTime_le_one J i).trans (by norm_num)))
    have h := normalized_square_le_fourth (X := X) (Y := Y) (t := t) (w := w)
    intro e
    rw [e,ENNReal.top_pow (by norm_num)] at h
    exact hw.not_ge h
  have hbound : (∫⁻ w, ENNReal.ofReal ((p w)^2) ∂Q) ≤ profileConstant C := by
    have hh : ∀ᵐ w ∂Q, ENNReal.ofReal ((p w)^2) ≤
        normalized X Y t fourthTest w / ENNReal.ofReal (s^2) := by
      filter_upwards [hfin,ord,pos] with w hf ho hp
      letI := gapProbability_prob (ho t) (hp t ((prefixTime_le_one J i).trans (by norm_num)))
      have h := normalized_square_le_fourth (X := X) (Y := Y) (t := t) (w := w)
      change ENNReal.ofReal (((normalized X Y t squareTest w).toReal/s)^2) ≤ _
      rw [div_pow,ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_pow ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hf]
      exact ENNReal.div_le_div_right h _
    refine (lintegral_mono_ae hh).trans ?_
    have e : (fun w => normalized X Y t fourthTest w / ENNReal.ofReal (s^2)) =
        fun w => normalized X Y t fourthTest w * (ENNReal.ofReal (s^2))⁻¹ := by funext w; rw [div_eq_mul_inv]
    rw [e,lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (by positivity)).ne')]
    refine (mul_le_mul_left hj _).trans_eq ?_
    unfold profileConstant
    rw [mul_assoc,ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top,mul_one]
  have int : Integrable (fun w => (p w)^2) Q :=
    (lintegral_ofReal_ne_top_iff_integrable (mp.pow_const 2).aestronglyMeasurable (ae_of_all _ fun w => sq_nonneg _)).mp
      (lt_of_le_of_lt hbound (lt_top_iff_ne_top.mpr (profileConstant_finite C))).ne
  have hp := (memLp_two_iff_integrable_sq mp.aestronglyMeasurable).mpr int
  refine ⟨hp,?_,hfin⟩
  rw [← ofReal_integral_eq_lintegral_ofReal int (ae_of_all _ fun w => sq_nonneg _)] at hbound
  have h' := ENNReal.toReal_mono (profileConstant_finite C) hbound
  rwa [ENNReal.toReal_ofReal (integral_nonneg fun w => sq_nonneg _)] at h'

end Unified.Local16
#print axioms Unified.Local16.profile_moment_sq
