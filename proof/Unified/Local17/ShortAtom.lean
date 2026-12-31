import Unified.Local17.ShortKernel
import Unified.Local17.PinShort08
import Mathlib.MeasureTheory.Function.Holder

open MeasureTheory Set Filter SheTheorem Unified ProbabilityTheory
open scoped ENNReal NNReal Topology
noncomputable section
namespace Unified.Local17.Short

variable {D δ v b : ℝ} (x : ℝ)

def C (l : ℝ) := Real.sqrt (factor 2 * 4 * l^(1/2:ℝ))

theorem C_nonneg (l : ℝ) : 0 ≤ C l := Real.sqrt_nonneg _

theorem C_sq {l : ℝ} (hl : 0 ≤ l) : C l ^ 2 = factor 2 * 4 * l^(1/2:ℝ) := Real.sq_sqrt (by unfold factor; positivity)

theorem norm_eq {f : ℝ × ℝ → ℝ} (hf : Measurable f) (hn : ∀ p, 0 ≤ f p)
    (v δ : ℝ) :
    eLpNorm f 2 (strip v δ) =
      (∫⁻ p, ENNReal.ofReal (f p) ^ (2:ℝ) ∂strip v δ) ^ (1/2:ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, Real.eNorm_eq_ofReal_abs,abs_of_nonneg (hn _)]

theorem causal_norm (hD : 1 ≤ D-δ) (hv : b ≤ v) (hv' : v ≤ δ) (hu : δ-b ≤ 1) (z : ℝ) :
    MemLp (causal D x v z) 2 (strip v δ) ∧
    eLpNorm (causal D x v z) 2 (strip v δ) ≤ ENNReal.ofReal (C (δ-b) * w D x (v,z)) := by
  have hm : Measurable (causal D x v z) := by
    simp_rw [funext (causal_eq x hD hv' z)]
    exact measurable_const.mul (measurable_quotient D x v z)
  have hn : ∀ p, 0 ≤ causal D x v z p :=
    fun p => mul_nonneg (heatKernel_nonneg _ _) (heatKernel_nonneg _ _)
  have hw : 0 ≤ w D x (v,z) := heatKernel_nonneg _ _
  suffices h : eLpNorm (causal D x v z) 2 (strip v δ) ≤ ENNReal.ofReal (C (δ-b) * w D x (v,z)) from
    ⟨(memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr (h.trans_lt ENNReal.ofReal_lt_top), h⟩
  rw [norm_eq hm hn]
  apply (ENNReal.rpow_le_rpow (causal_sq x hD hv hv' hu z) (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq
  rw [← C_sq (sub_nonneg.mpr (hv.trans hv')), ← mul_pow, ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num),
    ← Real.sqrt_eq_rpow, Real.sqrt_sq (mul_nonneg (C_nonneg _) hw)]

open Unified.Conv
variable {r T s : ℝ≥0}

def window (v δ : ℝ) : Set (ℝ × ℝ) := Ioo v δ ×ˢ univ

theorem measurable_window (v δ : ℝ) : MeasurableSet (window v δ) :=
  measurableSet_Ioo.prod MeasurableSet.univ

theorem window_norm (f : ℝ × ℝ → ℝ) (v δ : ℝ) :
    eLpNorm ((window v δ).indicator f) 2 volume = eLpNorm f 2 (strip v δ) := by
  rw [eLpNorm_indicator_eq_eLpNorm_restrict (measurable_window v δ).nullMeasurableSet,
    Measure.volume_eq_prod ℝ ℝ,strip,Measure.restrict_prod_eq_prod_univ]
  rfl

theorem mask_mem (hD : 1 ≤ D-(T:ℝ)) :
    MemLp ((window 0 T).indicator (w D x)) ∞ volume := by
  apply memLp_top_of_bound ((measurable_w D x).indicator
    (measurable_window 0 T)).aestronglyMeasurable (Real.sqrt (2*Real.pi))⁻¹
  filter_upwards with p
  by_cases hp : p ∈ window 0 T
  · have ht : p.1 < (T:ℝ) := hp.1.2
    have hh : 1 ≤ D-p.1 := by linarith
    have h : 0 < D-p.1 := by linarith
    rw [indicator_of_mem hp,w,Real.norm_of_nonneg (heatKernel_nonneg _ _)]
    apply (heatKernel_le_at_zero h (x-p.2)).trans
    simp only [heatKernel,ite_eq_left h,zero_pow (by decide : 2 ≠ 0),neg_zero,zero_div,
      Real.exp_zero,mul_one]
    exact inv_anti₀ (by positivity) (Real.sqrt_le_sqrt
      (le_mul_of_one_le_right (by positivity) hh))
  · rw [indicator_of_notMem hp,norm_zero]
    positivity

def weight (hD : 1 ≤ D-(T:ℝ)) : Space →L[ℝ] Space :=
  (ContinuousLinearMap.lsmul ℝ ℝ).holderL volume ∞ 2 2 ((mask_mem x hD).toLp _)

theorem weight_ae (hD : 1 ≤ D-(T:ℝ)) (f : Space) :
    ⇑(weight x hD f) =ᵐ[volume] fun p => (window 0 T).indicator (w D x) p * f p := by
  refine ((ContinuousLinearMap.lsmul ℝ ℝ).coeFn_holder (r := 2)
    ((mask_mem x hD).toLp _) f).trans ?_
  filter_upwards [(mask_mem x hD).coeFn_toLp] with p hp
  rw [hp]
  rfl

theorem weight_atom_ae (hD : 1 ≤ D-(T:ℝ)) (s : ℝ≥0) (z : ℝ) :
    ⇑(weight x hD (atom T s z)) =ᵐ[volume] (window s T).indicator (causal D x s z) := by
  filter_upwards [weight_ae x hD (atom T s z),atom_ae T s z] with p hw ha
  rw [hw,ha]
  by_cases h : (s:ℝ) < p.1 ∧ p.1 < (T:ℝ)
  · rw [ite_eq_left h,indicator_of_mem (show p ∈ window 0 T from
      ⟨⟨s.val_nonneg.trans_lt h.1,h.2⟩,trivial⟩),
      indicator_of_mem (show p ∈ window s T from ⟨h,trivial⟩),
      ← neg_sub p.2 z,heatKernel_neg]
    rfl
  · rw [ite_eq_right h,mul_zero,indicator_of_notMem (show p ∉ window s T from fun hp => h hp.1)]

theorem weight_atom (hD : 1 ≤ D-(T:ℝ)) (hr : r ≤ s) (hs : s ≤ T) (hu : (T:ℝ)-r ≤ 1) (z : ℝ) :
    ‖weight x hD (atom T s z)‖ ≤ C ((T:ℝ)-r) * heatKernel (D-s) (x-z) := by
  rw [Lp.norm_def,eLpNorm_congr_ae (weight_atom_ae x hD s z),window_norm]
  have hb := (causal_norm x hD (NNReal.coe_le_coe.mpr hr) (NNReal.coe_le_coe.mpr hs) hu z).2
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg (C_nonneg _) (heatKernel_nonneg _ _)))

theorem weight_atom_sq (hD : 1 ≤ D-(T:ℝ)) (hr : r ≤ s) (hs : s ≤ T) (hu : (T:ℝ)-r ≤ 1) (z : ℝ) :
    ‖weight x hD (atom T s z)‖^2 ≤ factor 2 * 4 * ((T:ℝ)-r)^(1/2:ℝ) * (heatKernel (D-s) (x-z))^2 := by
  simpa only [mul_pow,C_sq (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hr.trans hs)))] using pow_le_pow_left₀ (norm_nonneg _)
    (weight_atom x hD hr hs hu z) 2

end Unified.Local17.Short

#check Unified.Local17.Short.C
#print axioms Unified.Local17.Short.C
#check Unified.Local17.Short.C_nonneg
#print axioms Unified.Local17.Short.C_nonneg
#check Unified.Local17.Short.C_sq
#print axioms Unified.Local17.Short.C_sq
#check Unified.Local17.Short.norm_eq
#print axioms Unified.Local17.Short.norm_eq
#check Unified.Local17.Short.causal_norm
#print axioms Unified.Local17.Short.causal_norm
#check Unified.Local17.Short.window
#print axioms Unified.Local17.Short.window
#check Unified.Local17.Short.measurable_window
#print axioms Unified.Local17.Short.measurable_window
#check Unified.Local17.Short.window_norm
#print axioms Unified.Local17.Short.window_norm
#check Unified.Local17.Short.mask_mem
#print axioms Unified.Local17.Short.mask_mem
#check Unified.Local17.Short.weight
#print axioms Unified.Local17.Short.weight
#check Unified.Local17.Short.weight_ae
#print axioms Unified.Local17.Short.weight_ae
#check Unified.Local17.Short.weight_atom_ae
#print axioms Unified.Local17.Short.weight_atom_ae
#check Unified.Local17.Short.weight_atom
#print axioms Unified.Local17.Short.weight_atom
#check Unified.Local17.Short.weight_atom_sq
#print axioms Unified.Local17.Short.weight_atom_sq
