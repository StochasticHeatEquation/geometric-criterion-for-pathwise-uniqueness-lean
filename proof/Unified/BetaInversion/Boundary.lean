import Unified.BetaInversion.Weight

namespace Unified.BetaInversion
open Set MeasureTheory Filter Function Polynomial
open scoped ENNReal NNReal Topology

noncomputable def boundaryProduct (p d v : ℝ) (b : ℝ[X]) (s : ℝ) :=
  (1-decay d s)^p * flowed b v s

theorem decay_deriv {d : ℝ} (hd : 0 < d) (s : ℝ) :
    HasDerivAt (decay d) (-decay d s/d) s := by
  have hlin := ((hasDerivAt_id s).neg.div_const d)
  convert (Real.hasDerivAt_exp (-s/d)).comp s hlin using 1
  · rfl
  simp [decay]
  ring

theorem boundaryProduct_deriv {p d v s : ℝ} (hp : 0 < p) (hd : 0 < d)
    (hv : v ∈ Ioo (0:ℝ) 1) (hs : 0 < s) (b : ℝ[X]) :
    HasDerivAt (boundaryProduct p d v b)
      ((p/d) * (decay d s * (weight p d s * flowed b v s)) +
       (1-decay d s) * (weight p d s * flowed (D b) v s)) s := by
  have he := decay_range hd hs
  have h1 := (hasDerivAt_const s (1:ℝ)).sub (decay_deriv hd s)
  have h2 := (Real.hasDerivAt_rpow_const (x:=1-decay d s) (p:=p) (Or.inl (sub_pos.mpr he.2).ne')).comp s h1
  convert h2.mul (flowed_deriv hv s b) using 1
  · rfl
  simp only [weight, Pi.sub_apply, Function.comp_apply]
  have heq : (1-decay d s)^p = (1-decay d s) * (1-decay d s)^(p-1) := by
    rw [show (1-decay d s) * (1-decay d s)^(p-1) = (1-decay d s)^(1:ℝ) * (1-decay d s)^(p-1) by rw [Real.rpow_one],
      ← Real.rpow_add (sub_pos.mpr he.2)]
    congr 1
    ring
  rw [heq]
  ring

theorem boundaryProduct_continuousAt_zero {p d v : ℝ} (hp : 0 < p)
    (hv : v ∈ Ioo (0:ℝ) 1) (b : ℝ[X]) :
    ContinuousAt (boundaryProduct p d v b) 0 := by
  have hdec : Continuous (decay d) := by unfold decay; fun_prop
  have h1 : ContinuousAt (fun s => 1-decay d s) 0 := continuousAt_const.sub hdec.continuousAt
  have h2 := (Real.continuousAt_rpow_const (1-decay d 0) p (Or.inr hp.le)).comp_of_eq h1 rfl
  exact h2.mul (flowed_deriv hv 0 b).continuousAt

theorem boundaryProduct_zero {p d v : ℝ} (hp : 0 < p) (b : ℝ[X]) :
    boundaryProduct p d v b 0 = 0 := by
  simp [boundaryProduct, decay, Real.zero_rpow hp.ne']

theorem boundaryProduct_tendsto_zero {p d v : ℝ} (hp : 0 < p) (hd : 0 < d)
    (hv : v ∈ Ioo (0:ℝ) 1) (b : ℝ[X]) :
    Tendsto (boundaryProduct p d v b) atTop (𝓝 0) := by
  have hflow := flowed_tendsto_zero hv b
  have hnorm := hflow.norm
  simp only [norm_zero] at hnorm
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hnorm.neg) hnorm
  · filter_upwards [Ioi_mem_atTop (0:ℝ)] with s hs
    have he := decay_range hd hs
    unfold boundaryProduct
    have hpow : 0 ≤ (1-decay d s)^p := Real.rpow_nonneg (sub_nonneg.mpr he.2.le) _
    have hpow1 : (1-decay d s)^p ≤ 1 := Real.rpow_le_one (sub_nonneg.mpr he.2.le) (by linarith [he.1]) hp.le
    have h := mul_le_mul_of_nonneg_left (neg_abs_le (flowed b v s)) hpow
    nlinarith [mul_le_mul_of_nonneg_right hpow1 (abs_nonneg (flowed b v s))]
  · filter_upwards [Ioi_mem_atTop (0:ℝ)] with s hs
    have he := decay_range hd hs
    unfold boundaryProduct
    have hpow : 0 ≤ (1-decay d s)^p := Real.rpow_nonneg (sub_nonneg.mpr he.2.le) _
    have hpow1 : (1-decay d s)^p ≤ 1 := Real.rpow_le_one (sub_nonneg.mpr he.2.le) (by linarith [he.1]) hp.le
    rw [Real.norm_eq_abs]
    calc
      _ ≤ (1-decay d s)^p * |flowed b v s| := mul_le_mul_of_nonneg_left (le_abs_self _) hpow
      _ ≤ _ := mul_le_of_le_one_left (abs_nonneg _) hpow1

theorem boundaryProduct_deriv_integrable {p d v : ℝ} (hp : 0 < p) (hp1 : p < 1) (hd : 0 < d)
    (hv : v ∈ Ioo (0:ℝ) 1) (b : ℝ[X]) :
    IntegrableOn (fun s => (p/d) * (decay d s * (weight p d s * flowed b v s)) +
      (1-decay d s) * (weight p d s * flowed (D b) v s)) (Ioi 0) := by
  apply ((weighted_flow_decay_integrable hp hp1 hd hv b).const_mul (p/d)).add
  have hi := weight_flow_integrable hp hp1 hd hv (D b)
  have hc : Continuous (fun s => 1-decay d s) := by unfold decay; fun_prop
  apply hi.norm.mono' (hc.aestronglyMeasurable.mul hi.1)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  change ‖(1-decay d s)*(weight p d s*flowed (D b) v s)‖ ≤ ‖weight p d s * flowed (D b) v s‖
  have he := decay_range hd hs
  rw [norm_mul,Real.norm_of_nonneg (sub_nonneg.mpr he.2.le)]
  exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [he.1])

theorem weightedFlow_identity {p d v : ℝ} (hp : 0 < p) (hp1 : p < 1) (hd : 0 < d)
    (hv : v ∈ Ioo (0:ℝ) 1) (b : ℝ[X]) :
    (∫ s in Ioi 0, decay d s * ((p/d) * (weight p d s * flowed b v s) - weight p d s * flowed (D b) v s)) =
      R p d b v := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto (boundaryProduct_continuousAt_zero hp hv b).continuousWithinAt
    (fun s hs => boundaryProduct_deriv hp hd hv hs b) (boundaryProduct_deriv_integrable hp hp1 hd hv b)
    (boundaryProduct_tendsto_zero hp hd hv b)
  rw [boundaryProduct_zero hp,sub_zero] at h
  rw [R_eq_neg_integral hp hp1 hd hv]
  have hEq : (fun s => (p/d)*(decay d s*(weight p d s*flowed b v s)) +
    (1-decay d s)*(weight p d s*flowed (D b) v s)) =
    (fun s => decay d s*((p/d)*(weight p d s*flowed b v s)-weight p d s*flowed (D b) v s) +
      weight p d s * flowed (D b) v s) := by ext; ring
  rw [hEq, integral_add _ (weight_flow_integrable hp hp1 hd hv (D b))] at h
  · linarith
  · have h1 := (weighted_flow_decay_integrable hp hp1 hd hv b).const_mul (p/d)
    have h2 := weighted_flow_decay_integrable hp hp1 hd hv (D b)
    apply (h1.sub h2).congr
    filter_upwards [] with s
    change (p/d)*(decay d s*(weight p d s*flowed b v s)) - decay d s*(weight p d s*flowed (D b) v s) = _
    ring

end Unified.BetaInversion
