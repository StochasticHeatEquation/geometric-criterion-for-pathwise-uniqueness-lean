import Unified.Local19.Majorant
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The uniform majorant has mass 14, independently of either parameter. -/

noncomputable section
open Real Filter MeasureTheory
open scoped Topology

namespace Unified.Local19

def boundPrimitive (s : ℝ) := 14 * (1 - decayBound s) ^ (0.1 : ℝ)

theorem boundPrimitive_cont : Continuous boundPrimitive := by
  have h : Continuous (fun s => 1 - decayBound s) := by unfold decayBound; fun_prop
  exact continuous_const.mul (h.rpow_const (fun _ => Or.inr (by norm_num)))

theorem boundPrimitive_deriv (s : ℝ) (hs : 0 < s) :
    HasDerivAt boundPrimitive (paramBound s) s := by
  have hd : HasDerivAt decayBound (exp (-s / 1.4) * (-1 / 1.4)) s :=
    ((hasDerivAt_id' s).neg.div_const 1.4).exp
  have hp := ((hd.const_sub 1).rpow_const (p := (0.1:ℝ))
    (Or.inl (sub_pos.mpr (decayBound_lt hs)).ne')).const_mul 14
  rw [show (0.1:ℝ)-1 = -0.9 by norm_num] at hp
  unfold boundPrimitive paramBound
  convert hp using 1
  unfold decayBound
  ring

theorem boundPrimitive_limit : Tendsto boundPrimitive atTop (𝓝 14) := by
  have hd : Tendsto decayBound atTop (𝓝 0) := by
    have h : Tendsto (fun s : ℝ => s / 1.4) atTop atTop :=
      tendsto_atTop.2 fun b => by
        filter_upwards [eventually_ge_atTop (b*1.4)] with x hx
        exact (le_div_iff₀ (by norm_num : (0:ℝ) < 1.4)).mpr hx
    simpa only [Function.comp_def, ← neg_div, decayBound] using!
      tendsto_exp_neg_atTop_nhds_zero.comp h
  have h := ((tendsto_const_nhds (x := (1:ℝ))).sub hd).rpow_const
    (p := (0.1:ℝ)) (Or.inr (by norm_num))
  simpa using! h.const_mul 14

theorem paramBound_integrable : IntegrableOn paramBound (Set.Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg boundPrimitive_cont.continuousWithinAt
    (fun x hx => boundPrimitive_deriv x hx) (fun _ hx => paramBound_nonneg hx)
    boundPrimitive_limit

theorem paramBound_mass : (∫ s in Set.Ioi (0:ℝ), paramBound s) = 14 := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg (a := 0) (g' := paramBound) boundPrimitive_cont.continuousWithinAt
    (fun x hx => boundPrimitive_deriv x hx) (fun _ hx => paramBound_nonneg hx)
    boundPrimitive_limit]
  norm_num [boundPrimitive, decayBound, Real.zero_rpow]

end Unified.Local19
