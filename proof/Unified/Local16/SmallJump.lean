import Unified.Stable
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
Small marks in the jump case of the paper. The measure is exactly the one in
25b7dffd, components/setting.tex, as defined in Unified.Stable. The notation
I_l and the closed upper cutoff follow the proposed short-spatial-control-proof
(f286a45f, candidates.diff). No change of law is used in this calculation.
-/

open MeasureTheory Set Filter Unified.Stable
open scoped Topology ENNReal

noncomputable section
namespace Unified.Local16

variable (a : Index) {l : ℝ}

/-- The moment over positive marks up to and including the cutoff. -/
def smallMoment (a : Index) (l : ℝ) : ℝ :=
  ∫ z in Ioc (0 : ℝ) l, z ^ 2 ∂marks a

/-- The upper endpoint contributes no atom. -/
theorem marks_singleton (l : ℝ) : marks a {l} = 0 := by
  unfold marks
  exact measure_singleton l

theorem smallMoment_open (l : ℝ) :
    smallMoment a l = ∫ z in Ioo (0 : ℝ) l, z ^ 2 ∂marks a :=
  integral_Ioc_eq_integral_Ioo' (marks_singleton a l)

/-- Exact integrability threshold, with the same mark interval as in the tilt. -/
theorem moment_integrable_iff (hl : 0 < l) (p : ℝ) :
    IntegrableOn (fun z : ℝ => z ^ p) (Ioc 0 l) (marks a) ↔ a.val < p := by
  let : NullSingletonClass (marks a) := by unfold marks; infer_instance
  rw [integrableOn_Ioc_iff_integrableOn_Ioo, small_moment_iff a p hl]

theorem smallMoment_integrable (hl : 0 < l) :
    IntegrableOn (fun z : ℝ => z ^ 2) (Ioc 0 l) (marks a) := by
  simpa only [Real.rpow_two] using (moment_integrable_iff a hl 2).mpr a.property.2

theorem smallMoment_of_nonpos (hl : l ≤ 0) : smallMoment a l = 0 := by
  simp [smallMoment, Ioc_eq_empty_of_le hl]

theorem smallMoment_eq (hl : 0 ≤ l) :
    smallMoment a l = coefficient a / (2 - a.val) * l ^ (2 - a.val) := by
  have hα := a.property.2
  have hp : -1 < 1 - a.val := by linarith
  rw [smallMoment, marks, restrict_withDensity measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc, inter_eq_self_of_subset_left Ioc_subset_Ioi_self,
    integral_withDensity_eq_integral_toReal_smul (measurable_density a).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  calc
    _ = ∫ z in Ioc (0 : ℝ) l, coefficient a * z ^ (1 - a.val) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro z hz
      dsimp only
      rw [ENNReal.toReal_ofReal (density_pos a hz.1).le, smul_eq_mul, density,
        show 1 - a.val = -1 - a.val + 2 by ring, Real.rpow_add hz.1, Real.rpow_two,
        mul_assoc]
    _ = _ := by
      rw [integral_const_mul, ← intervalIntegral.integral_of_le hl, integral_rpow (.inl hp),
        show 1 - a.val + 1 = 2 - a.val by ring, Real.zero_rpow (sub_pos.mpr hα).ne']
      ring

theorem smallMoment_pos (hl : 0 < l) : 0 < smallMoment a l := by
  rw [smallMoment_eq a hl.le]
  exact mul_pos (div_pos (coefficient_pos a) (sub_pos.mpr a.property.2))
    (Real.rpow_pos_of_pos hl _)

theorem smallMoment_pos_iff (l : ℝ) : 0 < smallMoment a l ↔ 0 < l := by
  refine ⟨fun h => ?_, smallMoment_pos a⟩
  by_contra! hl
  exact h.ne' (smallMoment_of_nonpos a hl)

theorem smallMoment_lintegral (hl : 0 < l) :
    (∫⁻ z in Ioc (0 : ℝ) l, ENNReal.ofReal (z ^ 2) ∂marks a) =
      ENNReal.ofReal (smallMoment a l) := by
  exact (ofReal_integral_eq_lintegral_ofReal (smallMoment_integrable a hl)
    (ae_of_all _ fun z => sq_nonneg z)).symm

theorem cutoff_ratio_eq (hl : 0 < l) :
    l / smallMoment a l = (2 - a.val) / coefficient a * l ^ (a.val - 1) := by
  rw [smallMoment_eq a hl.le, show a.val - 1 = 1 - (2 - a.val) by ring,
    Real.rpow_sub hl 1, Real.rpow_one]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

theorem cutoff_ratio_tendsto :
    Tendsto (fun l => l / smallMoment a l) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hp := sub_pos.mpr a.property.1
  have ht := (Real.continuousAt_rpow_const 0 (a.val - 1) (.inr hp.le)).tendsto.const_mul
    ((2 - a.val) / coefficient a)
  simp only [Real.zero_rpow hp.ne', mul_zero] at ht
  refine (tendsto_nhdsWithin_of_tendsto_nhds ht).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with l hl using (cutoff_ratio_eq a hl).symm

end Unified.Local16
