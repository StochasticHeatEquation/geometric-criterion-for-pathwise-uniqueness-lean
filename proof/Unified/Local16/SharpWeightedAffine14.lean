import Unified.Local16.SharpWeightedBounds14
import Unified.DotTakeover.WindowBackward05
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Unified.Theory15.AfterCut
namespace SHEG14.SharpWeighted
open Unified Unified.Theory15.AfterCut Unified.Local16.Window05
variable {r s δ : ℝ≥0}

def affineTime (r s : ℝ≥0) (t : ℝ) := (r:ℝ) + (s:ℝ)*t
def affinePlane (r s : ℝ≥0) (p : ℝ × ℝ) := (affineTime r s p.1,space s p.2)
def jacobianInv (s : ℝ≥0) :=
  ENNReal.ofReal ((s:ℝ)⁻¹) * ENNReal.ofReal ((Real.sqrt (s:ℝ))⁻¹)

theorem jacobianInv_fin (s : ℝ≥0) : jacobianInv s ≠ ∞ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

theorem affine_time_volume (r : ℝ≥0) (hs : 0 < s) :
    Measure.map (affineTime r s) (volume : Measure ℝ) =
      ENNReal.ofReal ((s:ℝ)⁻¹) • volume := by
  have h : 0 < (s:ℝ) := hs
  have he : affineTime r s = (fun v : ℝ => (r:ℝ)+v) ∘ (fun v : ℝ => (s:ℝ)*v) := rfl
  have h_add : Measurable (fun v : ℝ => (r:ℝ)+v) := by fun_prop
  have h_mul : Measurable (fun v : ℝ => (s:ℝ)*v) := by fun_prop
  rw [he,← Measure.map_map h_add h_mul,Real.map_volume_mul_left h.ne',
    abs_of_pos (inv_pos.mpr h),Measure.map_smul,map_add_left_eq_self]
  exact h_add.aemeasurable

theorem affine_time_preimage (r : ℝ≥0) (hs : 0 < s) (δ : ℝ≥0) :
    affineTime r s ⁻¹' Ioc (r:ℝ) (time r s δ:ℝ) = Ioc (0:ℝ) (δ:ℝ) := by
  ext v
  change ((r:ℝ) < r+s*v ∧ r+s*v ≤ (time r s δ:ℝ)) ↔ 0 < v ∧ v ≤ δ
  simp only [time,NNReal.coe_add,NNReal.coe_mul,lt_add_iff_pos_right,
    add_le_add_iff_left,mul_pos_iff,show (0:ℝ) < s from hs,
    true_and,not_lt_of_ge (show (0:ℝ) ≤ s from s.coe_nonneg),false_and,or_false]
  constructor
  · exact fun h => ⟨h.1,le_of_mul_le_mul_left h.2 (show (0:ℝ) < s from hs)⟩
  · exact fun h => ⟨h.1,mul_le_mul_of_nonneg_left h.2 s.coe_nonneg⟩

theorem affine_time_strip (r : ℝ≥0) (hs : 0 < s) (δ : ℝ≥0) :
    Measure.map (affineTime r s) (volume.restrict (Ioc (0:ℝ) (δ:ℝ))) =
      ENNReal.ofReal ((s:ℝ)⁻¹) • volume.restrict (Ioc (r:ℝ) (time r s δ:ℝ)) := by
  rw [← affine_time_preimage r hs δ,← Measure.restrict_map (by unfold affineTime; fun_prop) measurableSet_Ioc,
    affine_time_volume r hs,Measure.restrict_smul]

theorem affine_slab (r : ℝ≥0) (hs : 0 < s) (δ : ℝ≥0) :
    MeasurePreserving (affinePlane r s) (slab 0 δ)
      (jacobianInv s • slab r (time r s δ)) := by
  have h : 0 < (s:ℝ) := hs
  have hh := Real.sqrt_pos.mpr h
  refine ⟨by unfold affinePlane affineTime space; fun_prop,?_⟩
  have he : affinePlane r s = Prod.map (affineTime r s) (space s) := rfl
  rw [he,slab_eq,slab_eq,NNReal.coe_zero,← Measure.map_prod_map _ _
    (by unfold affineTime; fun_prop) (by unfold space; fun_prop),
    affine_time_strip r hs δ,show space s = (fun x : ℝ => Real.sqrt (s:ℝ)*x) from rfl,
    Real.map_volume_mul_left hh.ne',abs_of_pos (inv_pos.mpr hh),
    Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,jacobianInv]

theorem affine_qmp (r : ℝ≥0) (hs : 0 < s) (δ : ℝ≥0) :
    QuasiMeasurePreserving (affinePlane r s) (slab 0 δ) (slab r (time r s δ)) := by
  refine ⟨(affine_slab r hs δ).measurable.aemeasurable,?_⟩
  rw [(affine_slab r hs δ).map_eq]
  exact Measure.smul_absolutelyContinuous

theorem pull_mem (hs : 0 < s) (f : E r (time r s δ)) :
    MemLp (⇑f ∘ affinePlane r s) 2 (slab 0 δ) :=
  ((Lp.memLp f).smul_measure (jacobianInv_fin s)).comp_measurePreserving (affine_slab r hs δ)

def pull (hs : 0 < s) (f : E r (time r s δ)) : E 0 δ :=
  (pull_mem hs f).toLp _

theorem pull_ae (hs : 0 < s) (f : E r (time r s δ)) :
    ⇑(pull hs f) =ᵐ[slab 0 δ] ⇑f ∘ affinePlane r s :=
  (pull_mem hs f).coeFn_toLp

theorem pull_add (hs : 0 < s) (f g : E r (time r s δ)) :
    pull hs (f+g) = pull hs f + pull hs g := by
  apply Lp.ext
  filter_upwards [pull_ae hs (f+g),pull_ae hs f,pull_ae hs g,
    Lp.coeFn_add (pull hs f) (pull hs g),(affine_qmp r hs δ).ae (Lp.coeFn_add f g)]
    with p hfg hf hg ha he
  rw [hfg,ha,Pi.add_apply,hf,hg,Function.comp_apply,Function.comp_apply,Function.comp_apply,he,Pi.add_apply]

theorem pull_smul (hs : 0 < s) (c : ℝ) (f : E r (time r s δ)) :
    pull hs (c • f) = c • pull hs f := by
  apply Lp.ext
  filter_upwards [pull_ae hs (c • f),pull_ae hs f,
    Lp.coeFn_smul c (pull hs f),(affine_qmp r hs δ).ae (Lp.coeFn_smul c f)]
    with p hcf hf ha he
  rw [hcf,ha,Pi.smul_apply,hf,Function.comp_apply,Function.comp_apply,he,Pi.smul_apply]

theorem pull_norm (hs : 0 < s) (f : E r (time r s δ)) :
    ‖pull hs f‖ = (jacobianInv s ^ (1/2:ℝ)).toReal * ‖f‖ := by
  rw [Lp.norm_def,eLpNorm_congr_ae (pull_ae hs f),
    eLpNorm_comp_measurePreserving ((Lp.memLp f).aestronglyMeasurable.smul_measure _)
      (affine_slab r hs δ),
    eLpNorm_smul_measure_of_ne_top (by simp) _ _ (Lp.memLp f).aestronglyMeasurable,
    smul_eq_mul,ENNReal.toReal_mul,Lp.norm_def]
  norm_num

def pullOp (r : ℝ≥0) (hs : 0 < s) (δ : ℝ≥0) :
    E r (time r s δ) →L[ℝ] E 0 δ :=
  ({toFun := pull hs, map_add' := pull_add hs, map_smul' := fun c f => pull_smul hs c f} :
    E r (time r s δ) →ₗ[ℝ] E 0 δ).mkContinuous
    (jacobianInv s ^ (1/2:ℝ)).toReal (fun f => le_of_eq (pull_norm hs f))

end SHEG14.SharpWeighted
#print axioms SHEG14.SharpWeighted.affine_slab
#print axioms SHEG14.SharpWeighted.pullOp
