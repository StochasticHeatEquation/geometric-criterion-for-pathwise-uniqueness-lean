import Unified.Local16.SharpWeightedAffine14
import Unified.Local16.SharpWeightedMappedStop14
import Unified.Theory15.MildAfterCutStart
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Unified.Theory15.AfterCut
namespace SHEG14.SharpWeighted
open Unified Unified.Theory15.AfterCut Unified.Local16.Window05
variable {r s δ : ℝ≥0} {D : ℝ}

section Multiply
variable {ν : Measure (ℝ × ℝ)} {w : ℝ × ℝ → ℝ} {B : ℝ}
variable (hw : Measurable w) (hb : ∀ᵐ p ∂ν, ‖w p‖ ≤ B) (hB : 0 ≤ B)

include hw hb hB in
theorem mul_mem (f : Lp ℝ 2 ν) : MemLp (fun p => w p * f p) 2 ν := by
  refine ((Lp.memLp f).const_mul B).mono
    (hw.aestronglyMeasurable.mul (Lp.memLp f).aestronglyMeasurable) ?_
  filter_upwards [hb] with p hp
  rw [norm_mul,norm_mul,Real.norm_of_nonneg hB]
  exact mul_le_mul_of_nonneg_right hp (norm_nonneg _)

def mulState (f : Lp ℝ 2 ν) : Lp ℝ 2 ν := (mul_mem hw hb hB f).toLp _

theorem mul_ae (f : Lp ℝ 2 ν) : ⇑(mulState hw hb hB f) =ᵐ[ν] fun p => w p * f p :=
  (mul_mem hw hb hB f).coeFn_toLp

theorem mul_add' (f g : Lp ℝ 2 ν) :
    mulState hw hb hB (f+g) = mulState hw hb hB f + mulState hw hb hB g := by
  apply Lp.ext
  filter_upwards [mul_ae hw hb hB (f+g),mul_ae hw hb hB f,mul_ae hw hb hB g,
    Lp.coeFn_add f g,Lp.coeFn_add (mulState hw hb hB f) (mulState hw hb hB g)]
    with p he hf hg ha hh
  rw [he,hh,Pi.add_apply,hf,hg,ha,Pi.add_apply,mul_add]

theorem mul_smul' (c : ℝ) (f : Lp ℝ 2 ν) :
    mulState hw hb hB (c • f) = c • mulState hw hb hB f := by
  apply Lp.ext
  filter_upwards [mul_ae hw hb hB (c • f),mul_ae hw hb hB f,
    Lp.coeFn_smul c f,Lp.coeFn_smul c (mulState hw hb hB f)]
    with p he hf ha hh
  rw [he,hh,Pi.smul_apply,hf,ha,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  ring

def mulOp : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν :=
  ({toFun := mulState hw hb hB, map_add' := mul_add' hw hb hB,
    map_smul' := mul_smul' hw hb hB} : Lp ℝ 2 ν →ₗ[ℝ] Lp ℝ 2 ν).mkContinuous B (fun f => by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [mul_ae hw hb hB f,hb] with p he h
      change ‖mulState hw hb hB f p‖ ≤ B * ‖f p‖
      rw [he,norm_mul]
      exact mul_le_mul_of_nonneg_right h (norm_nonneg _))
end Multiply

theorem exactWeight_meas (D : ℝ) : Measurable (exactWeight D) := by
  rw [← weight_eq]
  exact Unified.Local16.Weighted.measurable_w _

theorem weight_phys_bound (hD : 31+(δ:ℝ) ≤ D) :
    ∀ᵐ p ∂slab 0 δ, ‖exactWeight D p‖ ≤ heatKernel 31 0 := by
  filter_upwards [ae_restrict_mem (measurable_region 0 δ)] with p hp
  have hdt : 31 ≤ D-p.1 := by linarith [hp.1.2]
  have hpos : 0 < D-p.1 := by linarith
  rw [exactWeight,Real.norm_of_nonneg (heatKernel_nonneg _ _)]
  refine (heatKernel_le_at_zero hpos _).trans ?_
  simp only [heatKernel,if_pos hpos,if_pos (by norm_num : (0:ℝ) < 31),
    zero_pow (by norm_num : (2:ℕ) ≠ 0),neg_zero,zero_div,Real.exp_zero,mul_one]
  exact inv_anti₀ (by positivity) (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left hdt (by positivity)))

/-- Pull back to segment time/space and multiply by s^{-k} w_v(x).
The random normalization 1/B is kept separately as a predictable initial
factor, so no random linear operator is postulated. -/
def physicalOp (r : ℝ≥0) (hs : 0 < s) {δ : ℝ≥0} {D : ℝ}
    (hD : 31+(δ:ℝ) ≤ D) (k : ℝ) : E r (time r s δ) →L[ℝ] E 0 δ :=
  scale s k • (mulOp (exactWeight_meas D) (weight_phys_bound hD)
    (heatKernel_nonneg 31 0)).comp (pullOp r hs δ)

theorem physicalOp_ae (r : ℝ≥0) (hs : 0 < s) {δ : ℝ≥0} {D : ℝ}
    (hD : 31+(δ:ℝ) ≤ D) (k : ℝ) (f : E r (time r s δ)) :
    ⇑(physicalOp r hs hD k f) =ᵐ[slab 0 δ]
      fun p => scale s k * exactWeight D p * f (affinePlane r s p) := by
  change ⇑(scale s k • mulState (exactWeight_meas D) (weight_phys_bound hD)
      (heatKernel_nonneg 31 0) (pull hs f)) =ᵐ[slab 0 δ] _
  filter_upwards [Lp.coeFn_smul (scale s k) (mulState (exactWeight_meas D)
    (weight_phys_bound hD) (heatKernel_nonneg 31 0) (pull hs f)),
    mul_ae (exactWeight_meas D) (weight_phys_bound hD) (heatKernel_nonneg 31 0) (pull hs f),
    pull_ae hs f] with p he hw hf
  rw [he,Pi.smul_apply,hw,hf,Function.comp_apply,smul_eq_mul]
  ring

theorem heat_scale_all (hs : 0 < s) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    heatKernel t x = Real.sqrt (s:ℝ) * heatKernel ((s:ℝ)*t) (space s x) := by
  have h := kernel_scale (D:=t) (v:=0) hs ht (-x)
  simpa only [sub_zero,zero_sub,neg_neg,space,mul_neg] using h

theorem evolve_change (hs : 0 < s) (a γ : ℝ) (μ : FiniteMeasure ℝ) {t : ℝ}
    (ht : 0 < t) (x : ℝ) :
    HeatStart.evolve (rescaleMeasure s a γ μ) t x =
      scale s (k a γ) * HeatStart.evolve μ ((s:ℝ)*t) (space s x) := by
  have hp : 0 < Real.sqrt (s:ℝ) := Real.sqrt_pos_of_pos hs
  have he (z : ℝ) : space s (back s z) = z := mul_div_cancel₀ _ hp.ne'
  have hm : Measurable (back s) := by unfold back; fun_prop
  have hc : Continuous (fun z : ℝ => heatKernel t (x-z)) :=
    (continuous_heatKernel ht).comp (continuous_const.sub continuous_id)
  unfold rescaleMeasure HeatStart.evolve
  rw [FiniteMeasure.toMeasure_smul,FiniteMeasure.toMeasure_map,integral_smul_nnreal_measure,
    NNReal.smul_def,Real.coe_toNNReal _ (scale_pos hs _).le,smul_eq_mul,
    integral_map_of_stronglyMeasurable hm hc.stronglyMeasurable,← mass_scale hs a γ,mul_assoc]
  apply congrArg (scale s (massPower a γ) * ·)
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  have hh : space s (x - back s z) = space s x - z := by
    unfold space at *
    rw [mul_sub,he]
  rw [← hh,← heat_scale_all hs ht]

theorem physical_initial_ae (r : ℝ≥0) (hs : 0 < s) {δ : ℝ≥0} {D : ℝ}
    (hD : 31+(δ:ℝ) ≤ D) (a γ : ℝ) (μ : FiniteMeasure ℝ) :
    ⇑(physicalOp r hs hD (k a γ) (start r (time r s δ) μ)) =ᵐ[slab 0 δ]
      fun p => exactWeight D p * HeatStart.evolve (rescaleMeasure s a γ μ) p.1 p.2 := by
  filter_upwards [physicalOp_ae r hs hD (k a γ) (start r (time r s δ) μ),
    (affine_qmp r hs δ).ae (start_ae r (time r s δ) μ),
    ae_restrict_mem (measurable_region 0 δ)] with p he hf hp
  have ht : 0 < p.1 := hp.1.1
  rw [he,hf]
  change scale s (k a γ) * exactWeight D p *
    HeatStart.evolve μ (affineTime r s p.1-r) (space s p.2) = _
  rw [show affineTime r s p.1-r = (s:ℝ)*p.1 by unfold affineTime; ring,
    evolve_change hs a γ μ ht]
  ring

theorem normalizer_eq (hs : 0 < s) (X : Paths.Process Ω) (r : ℝ≥0) (a γ D : ℝ) (ω : Ω) :
    normalizer (Y X r s a γ 0 ω) D = initial X r s a γ D ω := by
  unfold normalizer initial B HeatStart.evolve
  simp only [NNReal.coe_zero,sub_zero]
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  rw [zero_sub,heatKernel_neg]

end SHEG14.SharpWeighted
#print axioms SHEG14.SharpWeighted.physicalOp_ae
#print axioms SHEG14.SharpWeighted.physical_initial_ae
