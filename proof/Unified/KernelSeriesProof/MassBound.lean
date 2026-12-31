import Unified.KernelSeriesProof.PositiveSeries
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal BigOperators
namespace Unified.KernelSeriesProof

theorem pow_integral_unit {p : ℝ} (hp : -1 < p) :
    (∫ x in Ioo (0:ℝ) 1, x^p) = 1/(p+1) := by
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    integral_rpow (Or.inl hp)]
  simp [Real.zero_rpow (by linarith : p+1 ≠ 0)]

theorem transformedTerm_mass {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (n : ℕ) :
    (∫⁻ x in Ioo (0:ℝ) 1, ENNReal.ofReal (transformedTerm ρ n x)) =
      ENNReal.ofReal (ρ / (((n:ℝ)+1-ρ)*((n:ℝ)+1))) := by
  have hN : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have h1 : -1 < (n:ℝ)-ρ := by linarith
  have h2 : -1 < (n:ℝ) := by linarith
  have hi : IntegrableOn (fun x : ℝ => x^((n:ℝ)-ρ)) (Ioo (0:ℝ) 1) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0:ℝ) < 1)).mpr h1
  have hj : IntegrableOn (fun x : ℝ => x^(n:ℝ)) (Ioo (0:ℝ) 1) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0:ℝ) < 1)).mpr h2
  have hm : IntegrableOn (transformedTerm ρ n) (Ioo (0:ℝ) 1) := by
    unfold transformedTerm
    simp only [← Real.rpow_natCast]
    exact hi.sub hj
  rw [← ofReal_integral_eq_lintegral_ofReal hm
    ((ae_restrict_mem measurableSet_Ioo).mono fun x hx => transformedTerm_nonneg hρ hx n)]
  unfold transformedTerm
  simp only [← Real.rpow_natCast]
  rw [integral_sub hi hj,pow_integral_unit h1,pow_integral_unit h2]
  congr 1
  have hp : 0 < (n:ℝ)+1-ρ := by linarith
  have hq : 0 < (n:ℝ)+1 := by positivity
  rw [show (n:ℝ)-ρ+1 = (n:ℝ)+1-ρ by ring]
  field_simp [ne_of_gt hp,ne_of_gt hq] <;> ring

theorem transformedTerm_mass_le {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (n : ℕ) :
    (∫⁻ x in Ioo (0:ℝ) 1, ENNReal.ofReal (transformedTerm ρ n x)) ≤
      ENNReal.ofReal (ρ/(1-ρ) * inverseSquares n) := by
  rw [transformedTerm_mass hρ hρ1 n]
  apply ENNReal.ofReal_le_ofReal
  unfold inverseSquares
  push_cast
  have hN : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have h1 : 0 < 1-ρ := sub_pos.mpr hρ1
  have h2 : 0 < (n:ℝ)+1 := by positivity
  have h3 : 0 < (n:ℝ)+1-ρ := by linarith
  have hh : (1-ρ)*((n:ℝ)+1) ≤ (n:ℝ)+1-ρ := by nlinarith [mul_nonneg hρ hN]
  have hden : (1-ρ)*((n:ℝ)+1)^2 ≤ ((n:ℝ)+1-ρ)*((n:ℝ)+1) := by
    nlinarith [mul_le_mul_of_nonneg_right hh h2.le]
  calc
    ρ / (((n:ℝ)+1-ρ)*((n:ℝ)+1)) ≤ ρ/((1-ρ)*((n:ℝ)+1)^2) :=
      div_le_div_of_nonneg_left hρ (by positivity) hden
    _ = ρ/(1-ρ) * (1/((n:ℝ)+1)^2) := by field_simp [ne_of_gt h1,ne_of_gt h2]

theorem transformed_mass_bound {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) :
    (∫⁻ x in Ioo (0:ℝ) 1, ENNReal.ofReal (transformed ρ x)) ≤
      ENNReal.ofReal (5*ρ/(3*(1-ρ))) := by
  have he : (fun x => ENNReal.ofReal (transformed ρ x)) =ᵐ[volume.restrict (Ioo (0:ℝ) 1)]
      fun x => ∑' n, ENNReal.ofReal (transformedTerm ρ n x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact transformed_series_enn hρ hx
  rw [lintegral_congr_ae he,lintegral_tsum (fun n => (transformedTerm_meas ρ n).ennreal_ofReal.aemeasurable)]
  refine (tsum_le_tsum (fun n => transformedTerm_mass_le hρ hρ1 n)).trans ?_
  have h0 : 0 ≤ ρ/(1-ρ) := div_nonneg hρ (sub_nonneg.mpr hρ1.le)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg h0 (by unfold inverseSquares; positivity))
    (inverseSquares_summable.mul_left _),tsum_mul_left]
  apply ENNReal.ofReal_le_ofReal
  calc
    ρ/(1-ρ) * ∑' n, inverseSquares n ≤ ρ/(1-ρ) * (5/3) := mul_le_mul_of_nonneg_left inverseSquares_bound h0
    _ = 5*ρ/(3*(1-ρ)) := by field_simp [sub_ne_zero.mpr hρ1.ne']

def transformY (a s : ℝ) := 1-Real.exp (-a*s)

theorem transformY_mem {a s : ℝ} (ha : 0 < a) (hs : 0 < s) : transformY a s ∈ Ioo (0:ℝ) 1 := by
  refine ⟨sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr ha) hs)),?_⟩
  unfold transformY
  linarith [Real.exp_pos (-a*s)]

theorem transformY_image {a : ℝ} (ha : 0 < a) : transformY a '' Ioi (0:ℝ) = Ioo 0 1 := by
  ext y
  constructor
  · rintro ⟨s,hs,rfl⟩
    exact transformY_mem ha hs
  · intro hy
    let s := -Real.log (1-y)/a
    have h1 : 0 < 1-y := sub_pos.mpr hy.2
    have h2 : 1-y < 1 := by linarith [hy.1]
    have hs : 0 < s := div_pos (neg_pos.mpr (Real.log_neg h1 h2)) ha
    refine ⟨s,hs,?_⟩
    unfold transformY s
    have he : -a * (-Real.log (1-y)/a) = Real.log (1-y) := by field_simp
    rw [he,Real.exp_log h1]
    ring

theorem transformY_deriv (a s : ℝ) : HasDerivAt (transformY a) (a * Real.exp (-a*s)) s := by
  have h := (((hasDerivAt_id s).const_mul (-a)).exp).const_sub 1
  convert h using 1
  · rfl
  · simp only [id_eq,mul_one]
    ring

theorem transformY_inj {a : ℝ} (ha : 0 < a) : InjOn (transformY a) (Ioi 0) := by
  intro s hs t ht he
  unfold transformY at he
  have hh : Real.exp (-a*s) = Real.exp (-a*t) := by linarith
  have h := Real.exp_injective hh
  nlinarith

theorem transformed_change {a ρ : ℝ} (ha : 0 < a) (hρ : 0 ≤ ρ) :
    (∫⁻ x in Ioo (0:ℝ) 1, ENNReal.ofReal (transformed ρ x)) =
      ENNReal.ofReal a * ∫⁻ s in Ioi (0:ℝ), ENNReal.ofReal (majorant a ρ s) := by
  rw [← transformY_image ha,lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    (fun s _ => (transformY_deriv a s).hasDerivWithinAt) (transformY_inj ha),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hpos : 0 < Real.exp (-a*s) := Real.exp_pos _
  rw [abs_of_nonneg (mul_nonneg ha.le hpos.le),← ENNReal.ofReal_mul (mul_nonneg ha.le hpos.le),
    ← ENNReal.ofReal_mul ha.le]
  congr 1
  unfold transformed transformY majorant
  rw [show (1-(1-Real.exp (-a*s)))=Real.exp (-a*s) by ring]
  field_simp

theorem majorant_nonneg {a ρ s : ℝ} (ha : 0 < a) (hρ : 0 ≤ ρ) (hs : 0 < s) :
    0 ≤ majorant a ρ s := by
  unfold majorant
  exact sub_nonneg.mpr (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (transformY_mem ha hs).1 (transformY_mem ha hs).2.le (neg_nonpos.mpr hρ))

theorem majorant_meas (a ρ : ℝ) : Measurable (majorant a ρ) := by unfold majorant; fun_prop

theorem majorant_mass_bound {a ρ : ℝ} (ha : 0 < a) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) :
    IntegrableOn (majorant a ρ) (Ioi (0:ℝ)) ∧
      (∫ s in Ioi (0:ℝ), majorant a ρ s) ≤ 5*ρ/(3*(1-ρ)*a) := by
  have he := transformed_mass_bound hρ hρ1
  rw [transformed_change ha hρ] at he
  have hmass : (∫⁻ s in Ioi (0:ℝ), ENNReal.ofReal (majorant a ρ s)) ≤
      ENNReal.ofReal (5*ρ/(3*(1-ρ)*a)) := by
    rw [show 5*ρ/(3*(1-ρ)*a) = (5*ρ/(3*(1-ρ)))/a by field_simp [ha.ne',sub_ne_zero.mpr hρ1.ne'],ENNReal.ofReal_div_of_pos ha,
      ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr ha).ne') (Or.inl ENNReal.ofReal_ne_top),
      mul_comm]
    exact he
  have hn : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] majorant a ρ := (ae_restrict_mem measurableSet_Ioi).mono fun s hs => majorant_nonneg ha hρ hs
  have hi : IntegrableOn (majorant a ρ) (Ioi (0:ℝ)) := by
    refine ⟨(majorant_meas a ρ).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_def]
    refine lt_of_le_of_lt (b:=ENNReal.ofReal (5*ρ/(3*(1-ρ)*a))) ?_ ENNReal.ofReal_lt_top
    refine (le_of_eq (lintegral_congr_ae ?_)).trans hmass
    filter_upwards [hn] with s hs
    rw [Real.enorm_eq_ofReal_abs,abs_of_nonneg hs]
  refine ⟨hi,?_⟩
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmass
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn,ENNReal.toReal_ofReal (integral_nonneg_of_ae hn),
    ENNReal.toReal_ofReal (by positivity)] at hh
  exact hh

end Unified.KernelSeriesProof
#print axioms Unified.KernelSeriesProof.majorant_mass_bound
