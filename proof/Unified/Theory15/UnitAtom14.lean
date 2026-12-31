import Unified.Theory15.UnitDecay14
import Unified.Theory15.MildAfterCutKernel
import Mathlib.MeasureTheory.Function.Holder

noncomputable section
open MeasureTheory Filter Set TopologicalSpace Topology SheTheorem
open scoped NNReal ENNReal
open SHEClosed.Weighted (unitBox bridge factor heat_slice)
namespace Unified.Theory15.UnitNoise14
open Unified.Theory15.AfterCut
open Unified.Tail
open scoped Unified.Conv

abbrev Q := slab 0 1
abbrev V := AfterCut.E 0 1

theorem Q_box : Q = unitBox := by
  rw [Q,slab,region,Measure.volume_eq_prod ℝ ℝ,← Measure.restrict_prod_eq_prod_univ,
    NNReal.coe_zero,NNReal.coe_one]
  <;> rfl

def multiplier (p : ℝ × ℝ) := wt p.1 p.2

theorem multiplier_meas : Measurable multiplier := by
  unfold multiplier wt heatKernel
  refine Measurable.ite (measurableSet_lt measurable_const
    (show Measurable (fun p : ℝ × ℝ => 4-2*p.1) by fun_prop)) ?_ measurable_const
  fun_prop

theorem wt_pos {s : ℝ} (hs : s ≤ 1) (y : ℝ) : 0 < wt s y :=
  heatKernel_pos (by linarith : 0 < 4-2*s) _

theorem multiplier_pos : ∀ᵐ p ∂Q, 0 < multiplier p := by
  filter_upwards [ae_restrict_mem (measurable_region 0 1)] with p hp
  exact wt_pos (by simpa using hp.1.2.le) _

theorem bounded : MemLp multiplier ∞ Q := by
  apply memLp_top_of_bound multiplier_meas.aestronglyMeasurable (Real.sqrt (2*Real.pi))⁻¹
  filter_upwards [ae_restrict_mem (measurable_region 0 1)] with p hp
  have hu : p.1 < 1 := by simpa using hp.1.2
  have hh : 1 ≤ 4-2*p.1 := by linarith
  have ht := zero_lt_one.trans_le hh
  unfold multiplier wt
  rw [Real.norm_of_nonneg (heatKernel_nonneg _ _)]
  refine (heatKernel_le_at_zero ht _).trans ?_
  simp only [heatKernel,if_pos ht,zero_pow (by norm_num : (2:ℕ) ≠ 0),neg_zero,
    zero_div,Real.exp_zero,mul_one]
  exact inv_anti₀ (by positivity) (Real.sqrt_le_sqrt
    (le_mul_of_one_le_right (by positivity) hh))

def weightOp : V →L[ℝ] V :=
  (ContinuousLinearMap.lsmul ℝ ℝ).holderL Q ∞ 2 2 (bounded.toLp _)

theorem weightOp_ae (f : V) : ⇑(weightOp f) =ᵐ[Q] fun p => multiplier p * f p := by
  refine ((ContinuousLinearMap.lsmul ℝ ℝ).coeFn_holder (r:=2) (bounded.toLp _) f).trans ?_
  filter_upwards [bounded.coeFn_toLp] with p hp
  rw [hp]
  <;> rfl

theorem kernel_norm {v : ℝ} (hv : 0 ≤ v) (y : ℝ) :
    eLpNorm (kernel v y) 2 unitBox ≤
      ENNReal.ofReal (Real.sqrt energyC) * ‖decay (v,y)‖ₑ := by
  have hm : Measurable (kernel v y) := by
    have hk : Measurable (fun p : ℝ × ℝ => heatKernel (p.1-v) (p.2-y)) := by
      unfold heatKernel
      refine Measurable.ite (measurableSet_lt measurable_const (measurable_fst.sub_const v))
        ?_ measurable_const
      fun_prop
    exact (hk.mul multiplier_meas).div_const _
  have hn (p : ℝ × ℝ) : 0 ≤ kernel v y p :=
    div_nonneg (mul_nonneg (heatKernel_nonneg _ _) (heatKernel_nonneg _ _)) (heatKernel_nonneg _ _)
  have hc := energy_nonneg
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    hm.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, Real.eNorm_of_nonneg (hn _)]
  refine (ENNReal.rpow_le_rpow (energy hv y) (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq ?_
  unfold decay
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    ← Real.sqrt_eq_rpow,Real.sqrt_div hc,Real.eNorm_of_nonneg (by positivity),
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),div_eq_mul_inv]

/-- On Q the unweighted kernel is also zero at and before the input time. -/
theorem atom_kernel (v : ℝ≥0) (y : ℝ) :
    ⇑(AfterCut.atom 0 1 v y) =ᵐ[Q] fun p => heatKernel (p.1-v) (p.2-y) := by
  filter_upwards [AfterCut.atom_ae 0 1 v y,ae_restrict_mem (measurable_region 0 1)]
    with p he hp
  rw [he,AfterCut.bracket]
  by_cases ht : (v:ℝ) < p.1
  · rw [if_pos (show (v:ℝ) < p.1 ∧ p.1 < ((1:ℝ≥0):ℝ) from ⟨ht,hp.1.2⟩)]
  · simp [ht,heatKernel,not_lt.mpr (sub_nonpos.mpr (le_of_not_gt ht))]

def WAtom (v : ℝ≥0) (y : ℝ) : V := weightOp (AfterCut.atom 0 1 v y)

theorem WAtom_ae (v : ℝ≥0) (y : ℝ) :
    ⇑(WAtom v y) =ᵐ[Q] fun p => multiplier p * heatKernel (p.1-v) (p.2-y) := by
  filter_upwards [weightOp_ae (AfterCut.atom 0 1 v y),atom_kernel v y] with p hw hp
  rw [WAtom,hw,hp]

theorem WAtom_bound {v : ℝ≥0} (hv : v ≤ 1) (y : ℝ) :
    ‖WAtom v y‖ₑ ≤ ‖wt v y‖ₑ * (ENNReal.ofReal (Real.sqrt energyC) * ‖decay (v,y)‖ₑ) := by
  have hw := wt_pos (by simpa using NNReal.coe_le_coe.mpr hv : (v:ℝ) ≤ 1) y
  have he : ⇑(WAtom v y) =ᵐ[Q] (wt v y • kernel v y) := by
    filter_upwards [WAtom_ae v y] with p hp
    rw [hp,Pi.smul_apply,smul_eq_mul,kernel,mul_div_cancel₀ _ hw.ne',mul_comm]
    <;> rfl
  rw [Lp.eNorm_def,eLpNorm_congr_ae he,eLpNorm_const_smul,Q_box]
  exact mul_le_mul_right (kernel_norm v.coe_nonneg y) _

theorem WAtom_meas : Measurable (Function.uncurry WAtom) :=
  weightOp.continuous.measurable.comp
    ((project_cont 0 1).measurable.comp (Conv.measurable_atom 1))

end Unified.Theory15.UnitNoise14
