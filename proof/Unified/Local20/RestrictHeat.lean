import Unified.Local20.MeasurableAtom
import Unified.ConvKernel
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! The bounded map taking the original whole-plane convolution to the
weighted slab. The excluded endpoints have zero time measure. -/
open MeasureTheory Set Filter SheTheorem Real
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local20

theorem slab_le : slab ≤ volume := by
  rw [Measure.volume_eq_prod ℝ ℝ]
  exact Measure.prod_mono Measure.restrict_le_self le_rfl

theorem slab_interior : ∀ᵐ p ∂slab, p.1 ∈ Ioo (0:ℝ) 1 := by
  unfold slab slabTime
  rw [← restrict_Ioo_eq_restrict_Icc]
  exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)

theorem weight_unit {p : ℝ × ℝ} (ht : p.1 ≤ 1) : ‖weight p‖ ≤ 1 := by
  have h : 0 < 4 - 2*p.1 := by linarith
  rw [Real.norm_of_nonneg (weight_pos ht p.2).le]
  refine (heatKernel_le_at_zero h p.2).trans ?_
  simp only [heatKernel, ite_eq_left h, zero_pow (by norm_num : 2 ≠ 0), neg_zero,
    zero_div, exp_zero, mul_one]
  apply inv_le_one_of_one_le₀
  apply Real.one_le_sqrt.mpr
  nlinarith [Real.two_le_pi, mul_nonneg (sub_nonneg.mpr Real.two_le_pi) (show 0 ≤ 1-p.1 by linarith)]

private theorem restrict_bound (x : Conv.Space) :
    ∀ᵐ p ∂slab, ‖(weight • (x : Field)) p‖ ≤ ‖x p‖ := by
  filter_upwards [slab_time_ae] with p ht
  change ‖weight p * x p‖ ≤ _
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (weight_unit ht.2)

private theorem restrict_mem (x : Conv.Space) : MemLp (weight • (x : Field)) 2 slab := by
  have h := (Lp.memLp x).mono_measure slab_le
  exact h.of_le (measurable_weight.aestronglyMeasurable.smul h.aestronglyMeasurable) (restrict_bound x)

private def wRestrict (x : Conv.Space) : Hilbert := (restrict_mem x).toLp _

private theorem restrict_ae (x : Conv.Space) : wRestrict x =ᵐ[slab] weight • (x : Field) :=
  (restrict_mem x).coeFn_toLp

private def restrictLinear : Conv.Space →ₗ[ℝ] Hilbert where
  toFun := wRestrict
  map_add' x y := by
    apply Lp.ext
    filter_upwards [restrict_ae (x+y),Lp.coeFn_add (wRestrict x) (wRestrict y),
      restrict_ae x,restrict_ae y,ae_mono slab_le (Lp.coeFn_add x y)] with p ha hb hc hd he
    rw [ha,hb,Pi.add_apply,hc,hd]
    change weight p * (x+y : Conv.Space) p = weight p * x p + weight p * y p
    rw [he,Pi.add_apply,mul_add]
  map_smul' c x := by
    change wRestrict (c • x) = c • wRestrict x
    apply Lp.ext
    filter_upwards [restrict_ae (c • x),Lp.coeFn_smul c (wRestrict x),
      restrict_ae x,ae_mono slab_le (Lp.coeFn_smul c x)] with p ha hb hc hd
    rw [ha,hb,Pi.smul_apply,hc]
    change weight p * (c • x : Conv.Space) p = c * (weight p * x p)
    rw [hd,Pi.smul_apply,smul_eq_mul,mul_left_comm]

def restrictHeat : Conv.Space →L[ℝ] Hilbert :=
  restrictLinear.mkContinuous 1 (by
    intro x
    rw [one_mul,Lp.norm_def,Lp.norm_def]
    apply ENNReal.toReal_mono (Lp.memLp x).eLpNorm_lt_top.ne
    refine le_trans ?_ (eLpNorm_mono_measure _ slab_le)
    apply eLpNorm_mono_ae (Lp.aestronglyMeasurable _)
    filter_upwards [restrict_ae x,restrict_bound x] with p hp h
    change ‖wRestrict x p‖ ≤ _
    rwa [hp])

theorem restrictHeat_ae (x : Conv.Space) : restrictHeat x =ᵐ[slab] weight • (x : Field) :=
  restrict_ae x

theorem restrictHeat_atom (v : ℝ≥0) (z : ℝ) :
    restrictHeat (Conv.atom 1 v z) = atom (v,z) := by
  apply Lp.ext
  by_cases h : (v:ℝ) ≤ 1
  · have ht : ((v:ℝ),z).1 ∈ Icc (0:ℝ) 1 := ⟨v.val_nonneg,h⟩
    filter_upwards [restrictHeat_ae (Conv.atom 1 v z),atom_ae ht,
      ae_mono slab_le (Conv.atom_ae 1 v z),slab_interior] with p ha hb hc hp
    rw [ha,hb]
    change weight p * (Conv.atom 1 v z) p = weightedKernel v z p
    rw [hc,NNReal.coe_one]
    by_cases hv : (v:ℝ) < p.1
    · rw [ite_eq_left (And.intro hv hp.2),show z-p.2 = -(p.2-z) by ring,heatKernel_neg]
      rfl
    · simp [weightedKernel,hv,heatKernel,not_lt.mpr (sub_nonpos.mpr (le_of_not_gt hv))]
  · have ht : ((v:ℝ),z).1 ∉ Icc (0:ℝ) 1 := fun hh => h hh.2
    rw [atom,dite_eq_right ht]
    filter_upwards [restrictHeat_ae (Conv.atom 1 v z),Lp.coeFn_zero ℝ 2 slab,
      ae_mono slab_le (Conv.atom_ae 1 v z),slab_interior] with p ha hb hc hp
    have hv : ¬(v:ℝ) < p.1 := fun hx => h (hx.trans hp.2).le
    rw [ha,hb]
    change weight p * (Conv.atom 1 v z) p = 0
    simp [hc,hv]

end Unified.Local20

#check Unified.Local20.restrictHeat_atom
#print axioms Unified.Local20.restrictHeat_ae
#print axioms Unified.Local20.restrictHeat_atom
