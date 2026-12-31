import Unified.Local16.BiasProfileMoment
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
open MeasureTheory ProbabilityTheory Set Filter Topology Unified Real
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local16
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] {X Y : Paths.Process Ω} {J : ℕ}

theorem profile_actual_regression {C : ℝ} (hC : 0 ≤ C)
    (hx : Adapted F X) (hy : Adapted F Y) (ordP : ∀ᵐ w ∂P, ∀ r, (Y r w : Measure ℝ) ≤ (X r w : Measure ℝ))
    (ac : Q ≪ P) (heat : NormalizedHeatInput Q F X Y)
    (pos : ∀ᵐ w ∂Q, ∀ t ≤ 2, 0 < massDifference X Y w t)
    (ini : ∀ᵐ w ∂Q, normalized X Y 0 fourthTest w ≤ ENNReal.ofReal (C*(prefixScale J : ℝ)^2))
    {i l : ℕ} (hil : i < l) (hl : l ≤ J) :
    Q[profileMoment X Y J i | F (prefixTime J l)] =ᵐ[Q]
      fun w => 1+(1/2:ℝ)^(l-i)*(profileMoment X Y J l w-1) := by
  let t := prefixTime J i
  let s := prefixTime J l
  let a : ℝ := prefixScale i
  let b : ℝ := prefixScale l
  let f := profileMoment X Y J i
  let g := profileMoment X Y J l
  have pa : 0 < a := by exact_mod_cast prefixScale_pos i
  have pb : 0 < b := by exact_mod_cast prefixScale_pos l
  have hst := prefixTime_strict hil hl
  have ht : t ≤ 2 := (prefixTime_le_one J i).trans (by norm_num)
  have hdiff : (t:ℝ)-s = a-b := prefixTime_diff hil.le hl
  have pab : b ≤ a := by exact_mod_cast prefixScale_antitone hil.le
  have hi := hil.le.trans hl
  obtain ⟨hf,_,hif⟩ := profile_moment_sq hC hx hy ordP ac heat pos ini hi
  obtain ⟨hg,_,hig⟩ := profile_moment_sq hC hx hy ordP ac heat pos ini hl
  have mg : Measurable[F s] g :=
    ((normalized_meas_actual hx hy ordP s (f := squareTest) (by unfold squareTest; fun_prop)).ennreal_toReal).div_const _
  let H : Ω → ℝ := fun w => (b*g w+(a-b))/a
  have mH : Measurable[F s] H := ((mg.const_mul b).add measurable_const).div_const _
  have intH : Integrable H Q := (((hg.integrable (by norm_num)).const_mul b).add (integrable_const _)).div_const _
  have nn (w : Ω) : 0 ≤ H w := by
    have p : 0 ≤ g w := div_nonneg ENNReal.toReal_nonneg pb.le
    dsimp [H]; positivity
  have ee : H = fun w => 1+(1/2:ℝ)^(l-i)*(g w-1) := by
    funext w
    have hratio : b/a = (1/2:ℝ)^(l-i) := prefixScale_ratio hil.le
    rw [← hratio]
    dsimp [H]
    field_simp
    ring
  have cond : H =ᵐ[Q] Q[f | F s] := by
    apply ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (hf.integrable (by norm_num))
      (fun _ _ _ => intH.integrableOn) ?_ mH.aestronglyMeasurable
    intro E he _
    have raw := normalized_square_heat_event heat (ordP.filter_mono ac.ae_le) pos hst ht he
    rw [hdiff] at raw
    have e₁ : ∀ᵐ w ∂Q.restrict E, ENNReal.ofReal (a*f w) = normalized X Y t squareTest w := by
      filter_upwards [ae_restrict_of_ae hif] with w hw
      change ENNReal.ofReal (a*((normalized X Y t squareTest w).toReal/a)) = _
      rw [← mul_div_assoc,mul_div_cancel_left₀ _ pa.ne',ENNReal.ofReal_toReal hw]
    have e₂ : ∀ᵐ w ∂Q.restrict E, ENNReal.ofReal (a*H w) = normalized X Y s squareTest w+ENNReal.ofReal (a-b) := by
      filter_upwards [ae_restrict_of_ae hig] with w hw
      change ENNReal.ofReal (a*((b*g w+(a-b))/a)) = _
      rw [← mul_div_assoc,mul_div_cancel_left₀ _ pa.ne']
      have eb : b*g w = (normalized X Y s squareTest w).toReal := by
        change b*((normalized X Y s squareTest w).toReal/b) = _
        rw [← mul_div_assoc,mul_div_cancel_left₀ _ pb.ne']
      rw [eb,ENNReal.ofReal_add ENNReal.toReal_nonneg (sub_nonneg.mpr pab),ENNReal.ofReal_toReal hw]
    rw [← lintegral_congr_ae e₁,← lintegral_congr_ae e₂] at raw
    rw [← ofReal_integral_eq_lintegral_ofReal ((hf.integrable (by norm_num)).const_mul a).integrableOn
        (ae_of_all _ fun w => mul_nonneg pa.le (div_nonneg ENNReal.toReal_nonneg pa.le)),
        ← ofReal_integral_eq_lintegral_ofReal (intH.const_mul a).integrableOn (ae_of_all _ fun w => mul_nonneg pa.le (nn w)),
        integral_const_mul,integral_const_mul] at raw
    have eqreal := congrArg ENNReal.toReal raw
    have ni : 0 ≤ a*(∫ w in E, f w ∂Q) := mul_nonneg pa.le (integral_nonneg (fun _ => div_nonneg ENNReal.toReal_nonneg pa.le))
    have nH : 0 ≤ a*(∫ w in E, H w ∂Q) := mul_nonneg pa.le (integral_nonneg nn)
    rw [ENNReal.toReal_ofReal ni,ENNReal.toReal_ofReal nH] at eqreal
    exact (mul_left_cancel₀ pa.ne' eqreal).symm
  exact cond.symm.trans (ae_of_all _ (congrFun ee))

end Unified.Local16
#print axioms Unified.Local16.profile_actual_regression
