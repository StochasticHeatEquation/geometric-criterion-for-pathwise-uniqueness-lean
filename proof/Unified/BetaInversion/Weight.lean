import Unified.BetaInversion.Flow
import Unified.KernelSeriesProof.MassBound

namespace Unified.BetaInversion
open Set MeasureTheory Filter Function Polynomial
open scoped ENNReal NNReal Topology

noncomputable def decay (d s : ℝ) := Real.exp (-s/d)
noncomputable def weight (p d s : ℝ) := (1-decay d s)^(p-1)
noncomputable def R (p d : ℝ) (b : ℝ[X]) (v : ℝ) :=
  b.eval v - ∫ s in Ioi 0, (weight p d s-1) * flowed (D b) v s

theorem decay_range {d s : ℝ} (hd : 0 < d) (hs : 0 < s) :
    decay d s ∈ Ioo (0:ℝ) 1 := by
  unfold decay
  exact ⟨Real.exp_pos _,Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos hs) hd)⟩

theorem weight_sub_integrable {p d : ℝ} (hp : 0 < p) (hp1 : p < 1) (hd : 0 < d) :
    IntegrableOn (fun s => weight p d s-1) (Ioi 0) := by
  have h := Unified.KernelSeriesProof.majorant_mass_bound (a := 1/d) (ρ := 1-p) (by positivity) (by linarith) (by linarith)
  apply h.1.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  unfold Unified.KernelSeriesProof.majorant weight decay
  congr 2 <;> ring

theorem weight_sub_nonneg {p d s : ℝ} (hp1 : p < 1) (hd : 0 < d) (hs : 0 < s) :
    0 ≤ weight p d s - 1 := by
  have he := decay_range hd hs
  unfold weight
  rw [sub_nonneg]
  exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos (sub_pos.mpr he.2) (by linarith [he.1]) (by linarith)

theorem weight_sub_flow_integrable {p d v : ℝ} (hp : 0 < p) (hp1 : p < 1) (hd : 0 < d)
    (hv : v ∈ Ioo (0:ℝ) 1) (b : ℝ[X]) :
    IntegrableOn (fun s => (weight p d s-1) * flowed b v s) (Ioi 0) := by
  obtain ⟨M,hM,hbound⟩ := flowed_bound hv b
  have hc : Continuous (flowed b v) := continuous_iff_continuousAt.mpr (fun s => (flowed_deriv hv s b).continuousAt)
  apply ((weight_sub_integrable hp hp1 hd).mul_const M).mono'
  · apply AEStronglyMeasurable.mul
    · exact (weight_sub_integrable hp hp1 hd).1
    · exact hc.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [norm_mul, Real.norm_of_nonneg (weight_sub_nonneg hp1 hd hs)]
    exact mul_le_mul_of_nonneg_left (hbound s hs.le).1 (weight_sub_nonneg hp1 hd hs)

theorem weight_flow_integrable {p d v : ℝ} (hp : 0 < p) (hp1 : p < 1) (hd : 0 < d)
    (hv : v ∈ Ioo (0:ℝ) 1) (b : ℝ[X]) :
    IntegrableOn (fun s => weight p d s * flowed b v s) (Ioi 0) := by
  apply ((weight_sub_flow_integrable hp hp1 hd hv b).add (flowed_integrable hv b)).congr
  filter_upwards [] with s
  change (weight p d s-1)*flowed b v s + flowed b v s = weight p d s * flowed b v s
  ring

theorem weighted_flow_decay_integrable {p d v : ℝ} (hp : 0 < p) (hp1 : p < 1) (hd : 0 < d)
    (hv : v ∈ Ioo (0:ℝ) 1) (b : ℝ[X]) :
    IntegrableOn (fun s => decay d s * (weight p d s * flowed b v s)) (Ioi 0) := by
  have hi := weight_flow_integrable hp hp1 hd hv b
  have hc : Continuous (decay d) := by unfold decay; fun_prop
  apply hi.norm.mono' (hc.aestronglyMeasurable.mul hi.1)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have he := decay_range hd hs
  change ‖decay d s * (weight p d s * flowed b v s)‖ ≤ ‖weight p d s * flowed b v s‖
  rw [norm_mul, Real.norm_of_nonneg he.1.le]
  exact mul_le_of_le_one_left (norm_nonneg _) he.2.le

theorem flowD_integral {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) (b : ℝ[X]) :
    ∫ s in Ioi 0, flowed (D b) v s = -b.eval v := by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun s _ => flowed_deriv hv s b)
    (flowed_integrable hv (D b)) (flowed_tendsto_zero hv b), zero_sub, flowed_zero]

theorem R_eq_neg_integral {p d v : ℝ} (hp : 0 < p) (hp1 : p < 1) (hd : 0 < d)
    (hv : v ∈ Ioo (0:ℝ) 1) (b : ℝ[X]) :
    R p d b v = -(∫ s in Ioi 0, weight p d s * flowed (D b) v s) := by
  unfold R
  have heq : (fun s => weight p d s * flowed (D b) v s) =
      (fun s => (weight p d s-1) * flowed (D b) v s + flowed (D b) v s) := by ext; ring
  rw [heq, integral_add (weight_sub_flow_integrable hp hp1 hd hv (D b)) (flowed_integrable hv (D b)), flowD_integral hv]
  ring

end Unified.BetaInversion
