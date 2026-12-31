import Unified.Local20.TimeDecay
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space

/-!
Space-time kernel estimate for weighted-noise-kernel-proof.tex (25b7dffd).
Use the exact slabTime and slab of SignedIdentity / ResidualClock at
24c8b2aa, i.e. closed endpoints. Every section at r ≤ v vanishes.
-/

open MeasureTheory Set Filter Real SheTheorem
open scoped ENNReal
noncomputable section
namespace Unified.Local20

abbrev slabTime : Measure ℝ := volume.restrict (Icc 0 1)
abbrev slab : Measure (ℝ × ℝ) := slabTime.prod volume

def energyConstant := 4 * lagConstant

theorem energyConstant_pos : 0 < energyConstant :=
  mul_pos (by norm_num) lagConstant_pos

theorem measurable_heat : Measurable (fun p : ℝ × ℝ => heatKernel p.1 p.2) := by
  unfold heatKernel
  refine Measurable.ite (measurableSet_lt measurable_const measurable_fst) ?_ measurable_const
  fun_prop

theorem measurable_weight : Measurable weight :=
  measurable_heat.comp ((measurable_const.sub (measurable_const.mul measurable_fst)).prodMk
    measurable_snd : Measurable (fun p : ℝ × ℝ => (4 - 2 * p.1, p.2)))

theorem measurable_weightedKernel (v z : ℝ) : Measurable (weightedKernel v z) :=
  measurable_weight.mul (measurable_heat.comp ((measurable_fst.sub measurable_const).prodMk
    (measurable_snd.sub measurable_const) :
      Measurable (fun p : ℝ × ℝ => (p.1 - v, p.2 - z))))

theorem kernel_zero {v r : ℝ} (hr : r ≤ v) (z y : ℝ) : weightedKernel v z (r,y) = 0 := by
  simp [weightedKernel, heatKernel, not_lt.mpr (sub_nonpos.mpr hr)]

private theorem lag_on_slab {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) (z : ℝ) :
    Integrable (lag v z) slabTime ∧
    (∫ r, lag v z r ∂slabTime) ≤ lagConstant / (1+|z|) := by
  have eq : lag v z =ᵐ[slabTime] (Ioc v 1).indicator (lag v z) := by
    filter_upwards [ae_restrict_mem (measurableSet_Icc (a := (0 : ℝ)) (b := 1))] with r hr
    rcases lt_or_ge v r with h|h
    · exact (indicator_of_mem (show r ∈ Ioc v 1 from ⟨h,hr.2⟩) _).symm
    rw [indicator_of_notMem (show r ∉ Ioc v 1 from fun hr => h.not_gt hr.1)]
    simp [lag, heatKernel, not_lt.mpr (show 2 * (r-v) ≤ 0 by linarith)]
  obtain ⟨hi,hm⟩ := lag_bound hv hv' z
  have hs : Ioc v 1 ∩ Icc (0:ℝ) 1 = Ioc v 1 :=
    inter_eq_left.mpr fun _ h => ⟨hv.trans h.1.le,h.2⟩
  refine ⟨?_, ?_⟩
  · exact (((integrable_indicator_iff measurableSet_Ioc).mpr hi).restrict
      (s := Icc 0 1)).congr eq.symm
  · rw [integral_congr_ae eq, integral_indicator measurableSet_Ioc]
    unfold slabTime
    rw [Measure.restrict_restrict measurableSet_Ioc, hs]
    exact hm

/-- The square is genuinely integrable on the output slab, with an explicit
uniform constant independent of the emitting time and position. -/
theorem weightedKernel_energy {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) (z : ℝ) :
    Integrable (fun p => weightedKernel v z p ^ 2) slab ∧
    (∫ p, weightedKernel v z p ^ 2 ∂slab) ≤
      energyConstant / (1+|z|) * weight (v,z)^2 := by
  let f := fun p => weightedKernel v z p ^ 2
  let m := fun r => ∫ y, f (r,y)
  let C := 4 * weight (v,z)^2
  have hf : Measurable f := (measurable_weightedKernel v z).pow_const 2
  have hm : StronglyMeasurable m :=
    hf.stronglyMeasurable.integral_prod_right' (ν := volume)
  have hp (r) : 0 ≤ m r := integral_nonneg fun _ => sq_nonneg _
  have hb : ∀ᵐ r ∂slabTime, Integrable (fun y => f (r,y)) volume ∧ m r ≤ C * lag v z r := by
    filter_upwards [ae_restrict_mem (measurableSet_Icc (a := (0:ℝ)) (b := 1))] with r hr
    rcases lt_or_ge v r with h|h
    · exact slice_bound hv h hr.2 z
    have h0 : 0 ≤ C * lag v z r := mul_nonneg (by unfold C; positivity)
      (mul_nonneg (heatKernel_nonneg _ _) (Real.exp_pos _).le)
    simpa [m,f,kernel_zero h] using h0
  obtain ⟨hi,he⟩ := lag_on_slab hv hv' z
  have hi' : Integrable m slabTime := (hi.const_mul C).mono' hm.aestronglyMeasurable
    (hb.mono fun r h => by rw [Real.norm_of_nonneg (hp r)]; exact h.2)
  have hfi : Integrable f slab := by
    refine (integrable_prod_iff hf.aestronglyMeasurable).mpr ⟨hb.mono fun _ h => h.1, ?_⟩
    simpa only [m,f,Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (_ : ℝ))] using hi'
  refine ⟨hfi, ?_⟩
  rw [integral_prod f hfi]
  apply (integral_mono_ae hi' (hi.const_mul C) (hb.mono fun _ h => h.2)).trans
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left he (show 0 ≤ C by unfold C; positivity)).trans_eq
    (by unfold C energyConstant; ring)

/-- Original integral ratio, with w_v(z) outside as in the source. -/
theorem weightedKernel_ratio {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) (z : ℝ) :
    (∫ p, (heatKernel (4-2*p.1) p.2 * heatKernel (p.1-v) (p.2-z))^2 ∂slab) /
      heatKernel (4-2*v) z ^ 2 ≤ energyConstant / (1+|z|) :=
  (div_le_iff₀ (pow_pos (weight_pos hv' z) 2)).mpr (weightedKernel_energy hv hv' z).2

theorem weightedKernel_memLp {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) (z : ℝ) :
    MemLp (weightedKernel v z) 2 slab :=
  (memLp_two_iff_integrable_sq (measurable_weightedKernel v z).aestronglyMeasurable).mpr
    (weightedKernel_energy hv hv' z).1

end Unified.Local20

#print axioms Unified.Local20.weightedKernel_ratio
#print axioms Unified.Local20.weightedKernel_memLp
