import Unified.Local17.LocalSurvival
import Mathlib.MeasureTheory.Measure.Regular

/-! Keep the joint pushforward of the given pair. The order event is
measurable even for singular initial data at ratio one. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local17.Physical

open TopologicalSpace in
theorem ordered_measure_event :
    MeasurableSet {z : FM × FM | (z.2 : Measure ℝ) ≤ (z.1 : Measure ℝ)} := by
    classical
    let B := countableBasis ℝ
    let U := fun i : Finset B => ⋃ j ∈ i, j.val
    have op (i : Finset B) : IsOpen (U i) :=
      isOpen_biUnion fun j _ => isOpen_of_mem_countableBasis j.property
    have eq : {z : FM × FM | (z.2 : Measure ℝ) ≤ (z.1 : Measure ℝ)} =
        ⋂ i : Finset B, {z : FM × FM | (z.2 : Measure ℝ) (U i) ≤ (z.1 : Measure ℝ) (U i)} := by
      ext z
      simp only [mem_ofPred_eq,mem_iInter]
      refine ⟨fun h i => h _,fun h => Measure.le_iff.mpr fun E _ => ?_⟩
      rw [E.measure_eq_iInf_isOpen (z.1 : Measure ℝ)]
      refine le_iInf fun G => le_iInf fun sub => le_iInf fun hg => ?_
      refine (measure_mono sub).trans ?_
      rw [hg.measure_eq_iSup_isCompact (z.2 : Measure ℝ)]
      refine iSup_le fun D => iSup_le fun hd => iSup_le fun cp => ?_
      let I := {j : B // j.val ⊆ G}
      have cov : D ⊆ ⋃ i : I, i.val.val := by
        intro x hx
        obtain ⟨a,ha,hx',hs⟩ := (isBasis_countableBasis ℝ).exists_subset_of_mem_open (hd hx) hg
        exact mem_iUnion.mpr ⟨⟨⟨a,ha⟩,hs⟩,hx'⟩
      obtain ⟨t,ht⟩ := cp.elim_finite_subcover (fun i : I => i.val.val)
        (fun i => isOpen_of_mem_countableBasis i.val.property) cov
      refine le_trans (measure_mono ?_) ((h (t.image Subtype.val)).trans (measure_mono ?_))
      · intro x hx
        obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp (ht hx)
        exact mem_iUnion₂.mpr ⟨i.val,Finset.mem_image_of_mem _ hi,hxi⟩
      · intro x hx
        obtain ⟨j,hj,hxj⟩ := mem_iUnion₂.mp hx
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
        exact i.property hxj
    rw [eq]
    refine MeasurableSet.iInter fun i => ?_
    have e : Measurable (fun ν : FM => (ν : Measure ℝ) (U i)) :=
      (Measure.measurable_coe (op i).measurableSet).comp measurable_subtypeVal
    exact measurableSet_le (e.comp measurable_snd) (e.comp measurable_fst)

theorem ordered_focus_difference {μ ν δ : FM} (h : μ = ν + δ) (s k : ℝ) :
    (focus s k 0 ν : Measure ℝ) ≤ (focus s k 0 μ : Measure ℝ) := by
  have d : (ν : Measure ℝ) ≤ (μ : Measure ℝ) := by
    rw [h]
    exact fun E => show (ν : Measure ℝ) E ≤ (ν : Measure ℝ) E + (δ : Measure ℝ) E from le_self_add
  have m := Measure.map_mono d (show Measurable (fun z : ℝ => (z-0)/Real.sqrt s) by fun_prop)
  exact fun E => mul_le_mul_right (m E) (ENNReal.ofReal (s^(-k-1/2)))

theorem ordered_disagree_iff {μ ν δ : FM} (h : μ = ν + δ) {b : ℝ} (hb : 0 < b) (k R : ℝ) :
    (focus b k 0 μ, focus b k 0 ν) ∈ (agree R)ᶜ ↔
      0 < (δ : Measure ℝ) (Icc (-(Real.sqrt b * R)) (Real.sqrt b * R)) := by
  have hs := Real.sqrt_pos.mpr hb
  have pre : (fun z : ℝ => (z-0)/Real.sqrt b) ⁻¹' Icc (-R) R =
      Icc (-(Real.sqrt b * R)) (Real.sqrt b * R) := by
    ext y
    simp only [mem_preimage,mem_Icc,sub_zero,le_div_iff₀ hs,div_le_iff₀ hs,neg_mul,mul_comm R]
  let f := fun z : ℝ => (z-0)/Real.sqrt b
  let c := ENNReal.ofReal (b^(-k-1/2))
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hb _)).ne'
  have mf : Measurable f := by unfold f; fun_prop
  change ¬ c * (μ : Measure ℝ).map f (Icc (-R) R) =
    c * (ν : Measure ℝ).map f (Icc (-R) R) ↔ _
  rw [ENNReal.mul_right_inj hc ENNReal.ofReal_ne_top,Measure.map_apply mf measurableSet_Icc,
    Measure.map_apply mf measurableSet_Icc,pre,h]
  let E := Icc (-(Real.sqrt b * R)) (Real.sqrt b * R)
  change (¬ (ν : Measure ℝ) E + (δ : Measure ℝ) E = (ν : Measure ℝ) E) ↔ _
  exact ⟨fun ne => pos_iff_ne_zero.mpr fun e => ne (by rw [e,add_zero]),
    fun p => (ENNReal.lt_add_right (measure_ne_top _ _) p.ne').ne'⟩

theorem ordered_four_moment (μ : FM) :
    moment μ 4 ≤ Real.sqrt 32 * moment μ 128 := by
  unfold moment
  rw [← integral_const_mul]
  refine integral_mono (moment_int _ (by norm_num : (0:ℝ)<4))
    ((moment_int _ (by norm_num : (0:ℝ)<128)).const_mul _) ?_
  intro z
  change heatKernel 4 z ≤ Real.sqrt 32 * heatKernel 128 z
  rw [heatKernel,ite_eq_left (by norm_num : (0:ℝ)<4),heatKernel,
    ite_eq_left (by norm_num : (0:ℝ)<128),
    show 2*Real.pi*128 = 32*(2*Real.pi*4) by ring,
    Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 32),mul_inv,← mul_assoc,← mul_assoc,
    mul_inv_cancel₀ (by positivity : Real.sqrt 32 ≠ 0),one_mul]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg z]))
    (by positivity)

end Unified.Local17.Physical

#check Unified.Local17.Physical.ordered_measure_event
#print axioms Unified.Local17.Physical.ordered_measure_event
#check Unified.Local17.Physical.ordered_focus_difference
#print axioms Unified.Local17.Physical.ordered_focus_difference
#check Unified.Local17.Physical.ordered_disagree_iff
#print axioms Unified.Local17.Physical.ordered_disagree_iff
#check Unified.Local17.Physical.ordered_four_moment
#print axioms Unified.Local17.Physical.ordered_four_moment
