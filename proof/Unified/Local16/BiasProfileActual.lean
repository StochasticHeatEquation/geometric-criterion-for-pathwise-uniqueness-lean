import Unified.Local16.BiasNormalized
open MeasureTheory ProbabilityTheory Set Filter Topology Unified Real
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local16
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω} [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 m} {X Y : Paths.Process Ω} {J : ℕ}

def profileMoment (X Y : Paths.Process Ω) (J i : ℕ) (w : Ω) : ℝ :=
  (normalized X Y (prefixTime J i) squareTest w).toReal / (prefixScale i : ℝ)

theorem prefixScale_antitone : Antitone prefixScale := by
  intro i j h
  unfold prefixScale
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (pow_le_pow_right₀ (by norm_num) h)

theorem prefixTime_real {i J : ℕ} (hi : i ≤ J) :
    (prefixTime J i : ℝ) = (prefixScale i : ℝ)-(prefixScale J : ℝ) :=
  NNReal.coe_sub (prefixScale_antitone hi)

theorem prefixTime_diff {i l J : ℕ} (hi : i ≤ l) (hl : l ≤ J) :
    (prefixTime J i : ℝ)-(prefixTime J l : ℝ) = (prefixScale i : ℝ)-(prefixScale l : ℝ) := by
  rw [prefixTime_real (hi.trans hl),prefixTime_real hl]; ring

theorem prefixTime_strict {i l J : ℕ} (hi : i < l) (hl : l ≤ J) :
    prefixTime J l < prefixTime J i := by
  apply NNReal.coe_lt_coe.mp
  rw [prefixTime_real (hi.le.trans hl),prefixTime_real hl]
  apply sub_lt_sub_right
  change (↑(((2:ℝ≥0)^l)⁻¹):ℝ) < ↑(((2:ℝ≥0)^i)⁻¹)
  push_cast
  exact (inv_lt_inv₀ (by positivity) (by positivity)).mpr (pow_lt_pow_right₀ (by norm_num) hi)

theorem prefixScale_ratio {i l : ℕ} (hi : i ≤ l) :
    (prefixScale l : ℝ)/(prefixScale i : ℝ) = (1/2:ℝ)^(l-i) := by
  unfold prefixScale
  push_cast
  rw [← inv_pow,← inv_pow,show (2:ℝ)⁻¹=(1/2:ℝ) by norm_num]
  conv_lhs => rw [← Nat.sub_add_cancel hi,pow_add]
  exact mul_div_cancel_right₀ _ (by positivity)

theorem actual_profile_fourth {C : ℝ} (hC : 0 ≤ C)
    (heat : NormalizedHeatInput Q F X Y)
    (ord : ∀ᵐ w ∂Q, ∀ r, (Y r w : Measure ℝ) ≤ (X r w : Measure ℝ))
    (pos : ∀ᵐ w ∂Q, ∀ t ≤ 2, 0 < massDifference X Y w t)
    (ini : ∀ᵐ w ∂Q, normalized X Y 0 fourthTest w ≤
      ENNReal.ofReal (C*(prefixScale J : ℝ)^2))
    {i : ℕ} (hi : i ≤ J) :
    (∫⁻ w, normalized X Y (prefixTime J i) fourthTest w ∂Q) ≤
      ENNReal.ofReal 8*(ENNReal.ofReal C+gaussFourth)*ENNReal.ofReal ((prefixScale i : ℝ)^2) := by
  let s : ℝ := prefixScale i
  let h : ℝ := prefixScale J
  have hh : 0 ≤ h := by positivity
  have hs : 0 ≤ s := by positivity
  have he : h ≤ s := by exact_mod_cast prefixScale_antitone hi
  have hinit : (∫⁻ w, normalized X Y 0 fourthTest w ∂Q) ≤ ENNReal.ofReal (C*h^2) := by
    refine (lintegral_mono_ae ini).trans_eq ?_
    rw [lintegral_const,measure_univ,mul_one]
  have hstep : ENNReal.ofReal (C*h^2) ≤ ENNReal.ofReal C * ENNReal.ofReal (s^2) := by
    rw [← ENNReal.ofReal_mul hC]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh he 2) hC)
  by_cases e : prefixTime J i = 0
  · rw [e]
    refine hinit.trans (hstep.trans ?_)
    have h' : ENNReal.ofReal C ≤ ENNReal.ofReal 8*(ENNReal.ofReal C+gaussFourth) := by
      calc
        _ ≤ ENNReal.ofReal C+gaussFourth := le_self_add
        _ ≤ _ := le_mul_of_one_le_left (by positivity) (by norm_num)
    exact mul_le_mul_left h' _
  · have pt : 0 < prefixTime J i := pos_of_ne_zero e
    have h := normalized_fourth_heat_event heat ord pos pt ((prefixTime_le_one J i).trans (by norm_num))
      (E := univ) MeasurableSet.univ
    simp only [Measure.restrict_univ] at h
    have h' : ENNReal.ofReal (((prefixTime J i:ℝ)-0)^2) ≤ ENNReal.ofReal (s^2) := by
      rw [sub_zero]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) (by exact_mod_cast tsub_le_self (a := prefixScale i) (b := prefixScale J)) 2)
    rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
      lintegral_add_right (normalized X Y 0 fourthTest) measurable_const,lintegral_const,measure_univ,mul_one] at h
    refine h.trans ?_
    calc
      _ ≤ 8*(ENNReal.ofReal C*ENNReal.ofReal (s^2)+ENNReal.ofReal (s^2)*gaussFourth) :=
        mul_le_mul_right (add_le_add (hinit.trans hstep) (mul_le_mul_left h' _)) _
      _ = _ := by simp [s,mul_add,add_mul,mul_comm,mul_left_comm,mul_assoc]

end Unified.Local16
#print axioms Unified.Local16.actual_profile_fourth
