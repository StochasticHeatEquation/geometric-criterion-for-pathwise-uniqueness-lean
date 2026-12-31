import Unified.BridgeBudget
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open MeasureTheory Set Real Unified.Stable
open scoped NNReal ENNReal
noncomputable section
namespace Unified.BridgeScale

/-- Small and large jump contributions at unit amplitude. -/
def C (a : Index) : ℝ≥0∞ :=
  ENNReal.ofReal (coefficient a / (2-a.val)) + ENNReal.ofReal (coefficient a / (a.val-1))

theorem C_pos (a : Index) : 0 < C a :=
  (ENNReal.ofReal_pos.mpr (div_pos (coefficient_pos a) (sub_pos.mpr a.property.2))).trans_le
    le_self_add

theorem C_lt_top (a : Index) : C a < ∞ :=
  ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩

def weighted (a : Index) (x z : ℝ) :=
  ENNReal.ofReal (density a z) * cost (x * max z 0)

theorem small (a : Index) {x : ℝ} (hx : 0 < |x|) :
    (∫⁻ z in Ioc (0:ℝ) |x|⁻¹, weighted a x z) =
      ENNReal.ofReal (coefficient a / (2-a.val)) * ENNReal.ofReal (|x|^a.val) := by
  have hd := inv_pos.mpr hx
  have ha := a.property.2
  have hpow : -1 < 1-a.val := by linarith
  have hC := coefficient_pos a
  have hi : IntegrableOn (fun z => coefficient a * |x|^2 * z^(1-a.val)) (Ioc (0:ℝ) |x|⁻¹) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hd.le).mp
      (intervalIntegral.intervalIntegrable_rpow' hpow)).const_mul _
  calc
    _ = ∫⁻ z in Ioc (0:ℝ) |x|⁻¹,
        ENNReal.ofReal (coefficient a * |x|^2 * z^(1-a.val)) := by
      apply setLIntegral_congr_fun measurableSet_Ioc
      intro z hz
      have h₀ := hz.1
      have h₁ : |x| * z ≤ 1 :=
        (mul_le_mul_of_nonneg_left hz.2 hx.le).trans_eq (mul_inv_cancel₀ hx.ne')
      dsimp only [weighted,cost]
      rw [max_eq_left h₀.le, Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_pos h₀,
        ← ENNReal.ofReal_pow (mul_nonneg hx.le h₀.le),
        min_eq_left (ENNReal.ofReal_le_ofReal (show (|x| * z)^2 ≤ |x| * z by rw [sq]; exact mul_le_of_le_one_right (mul_nonneg hx.le h₀.le) h₁)),
        ← ENNReal.ofReal_mul (density_pos a h₀).le, density,
        show 1-a.val = -1-a.val+2 by ring, Real.rpow_add h₀, Real.rpow_two]
      congr 1
      ring
    _ = _ := by
      have hn : 0 ≤ᵐ[volume.restrict (Ioc (0:ℝ) |x|⁻¹)]
          (fun z : ℝ => coefficient a * |x|^2 * z^(1-a.val)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
        exact mul_nonneg (mul_nonneg hC.le (sq_nonneg _)) (Real.rpow_nonneg hz.1.le _)
      rw [← ofReal_integral_eq_lintegral_ofReal hi hn, integral_const_mul,
        ← intervalIntegral.integral_of_le hd.le, integral_rpow (.inl hpow),
        show 1-a.val+1 = 2-a.val by ring, Real.zero_rpow (sub_pos.mpr ha).ne',
        Real.inv_rpow hx.le, Real.rpow_sub hx, Real.rpow_two,
        ← ENNReal.ofReal_mul (div_pos hC (sub_pos.mpr ha)).le]
      congr 1
      field_simp
      ring

theorem large (a : Index) {x : ℝ} (hx : 0 < |x|) :
    (∫⁻ z in Ioi |x|⁻¹, weighted a x z) =
      ENNReal.ofReal (coefficient a / (a.val-1)) * ENNReal.ofReal (|x|^a.val) := by
  have hd := inv_pos.mpr hx
  have ha := a.property.1
  have hpow : -a.val < -1 := by linarith
  have hC := coefficient_pos a
  have hi : IntegrableOn (fun z => coefficient a * |x| * z^(-a.val)) (Ioi |x|⁻¹) :=
    (integrableOn_Ioi_rpow_of_lt hpow hd).const_mul _
  calc
    _ = ∫⁻ z in Ioi |x|⁻¹, ENNReal.ofReal (coefficient a * |x| * z^(-a.val)) := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro z hz
      have h₀ := hd.trans hz
      have h₁ : 1 ≤ |x| * z :=
        (mul_inv_cancel₀ hx.ne').symm.trans_le (mul_le_mul_of_nonneg_left hz.le hx.le)
      have hsq : |x| * z ≤ (|x| * z)^2 := by
        rw [sq]
        exact le_mul_of_one_le_right (mul_nonneg hx.le h₀.le) h₁
      dsimp only [weighted,cost]
      rw [max_eq_left h₀.le, Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_pos h₀,
        ← ENNReal.ofReal_pow (mul_nonneg hx.le h₀.le), min_eq_right (ENNReal.ofReal_le_ofReal hsq),
        ← ENNReal.ofReal_mul (density_pos a h₀).le, density,
        show -a.val = -1-a.val+1 by ring, Real.rpow_add_one h₀.ne']
      congr 1
      ring
    _ = _ := by
      have hn : 0 ≤ᵐ[volume.restrict (Ioi |x|⁻¹)]
          (fun z : ℝ => coefficient a * |x| * z^(-a.val)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
        exact mul_nonneg (mul_nonneg hC.le hx.le) (Real.rpow_nonneg (hd.trans hz).le _)
      rw [← ofReal_integral_eq_lintegral_ofReal hi hn, integral_const_mul,
        integral_Ioi_rpow_of_lt hpow hd, show -a.val+1 = 1-a.val by ring,
        Real.inv_rpow hx.le, Real.rpow_sub hx, Real.rpow_one,
        show 1-a.val = -(a.val-1) by ring, neg_div_neg_eq,
        ← ENNReal.ofReal_mul (div_pos hC (sub_pos.mpr ha)).le]
      congr 1
      field_simp

theorem cost_scale (a : Index) (x : ℝ) :
    (∫⁻ z, cost (x * max z 0) ∂marks a) = C a * ‖x‖ₑ ^ a.val := by
  have ha := zero_lt_one.trans a.property.1
  by_cases hx : x = 0
  · subst x
    simp [ENNReal.zero_rpow_of_pos ha]
  have hp := abs_pos.mpr hx
  have hm : Measurable (fun z : ℝ => cost (x * max z 0)) :=
    cost_cont.measurable.comp (measurable_const.mul (measurable_id.max measurable_const))
  rw [marks, lintegral_withDensity_eq_lintegral_mul _
    (measurable_density a).ennreal_ofReal hm, Real.eNorm_eq_ofReal_abs,
    ENNReal.ofReal_rpow_of_nonneg hp.le ha.le]
  change (∫⁻ z in Ioi (0:ℝ), weighted a x z) = _
  rw [← Ioc_union_Ioi_eq_Ioi (inv_pos.mpr hp).le,
    lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl), small a hp, large a hp,
    C, add_mul]

end Unified.BridgeScale
