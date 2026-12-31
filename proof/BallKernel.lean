import BallOutput

/-! Pairing with past probes and clipping on the actual filtered space. -/
noncomputable section
open MeasureTheory Metric Set Filter Topology SheTheorem
open scoped NNReal ENNReal InnerProductSpace
namespace Unified.Local20.DC30
open scoped Unified.Conv
open Past (Plane center radius radius_pos)
open Unified.Theory12 (planeNoise frame frame_value window_pred clip freeImpulse free_value
  Scatter scatter_preserves)
open Unified.Theory12.DC30 (lr)

theorem patch_before (n : ℕ) {p q : Plane} (h : q ∈ patch n p) : q.1 < p.1 := by
  rw [patch,mem_closedBall,Prod.dist_eq,Real.dist_eq] at h
  have hh := (abs_le.mp (max_le_iff.mp h).1).2
  have hc := (Past.center_mem n p).1.2
  linarith [radius_pos n]

theorem probe_kernel (n : ℕ) {p : Plane} (hp : p.1 < 1) (s : ℝ≥0) (y : ℝ) :
    ⟪probe n p,Conv.atom 1 s y⟫_ℝ = mean n p (freeImpulse 1 s y) := by
  rw [probe_eq,mean,mean]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem (show MeasurableSet (patch n p) from measurableSet_closedBall),
    ae_restrict_of_ae (Conv.atom_ae 1 s y)] with q hq he
  have ht := (patch_before n hq).trans hp
  rw [he,free_value,NNReal.coe_one]
  by_cases hs : (s:ℝ) < q.1
  · have h : q.1 - s ∈ Ioo (0:ℝ) 1 := ⟨sub_pos.mpr hs,by linarith [s.coe_nonneg]⟩
    rw [ite_eq_left ⟨hs,ht⟩,ite_eq_left h,← heatKernel_neg _ (y - q.2),neg_sub]
  · rw [ite_eq_right (fun h => hs h.1),
      ite_eq_right (fun h : q.1 - s ∈ Ioo (0:ℝ) 1 => hs (sub_pos.mp h.1))]

theorem probe_late (n : ℕ) {p : Plane} {s : ℝ≥0} (hs : p.1.toNNReal < s) (y : ℝ) :
    ⟪probe n p,Conv.atom 1 s y⟫_ℝ = 0 := by
  rw [probe_eq,mean]
  suffices h : (∫ q in patch n p, Conv.atom 1 s y q) = 0 by rw [h,mul_zero]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_restrict_mem (show MeasurableSet (patch n p) from measurableSet_closedBall),
    ae_restrict_of_ae (Conv.atom_ae 1 s y)] with q hq he
  have ht := patch_before n hq
  have ha : ¬((s:ℝ) < q.1 ∧ q.1 < ((1:ℝ≥0):ℝ)) := by
    intro h
    have hu := Real.toNNReal_mono (h.1.le.trans ht.le)
    rw [Real.toNNReal_coe] at hu
    exact hs.not_ge hu
  rw [he,ite_eq_right ha,Pi.zero_apply]

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {b X : Ω → Field} {B : ℝ}

theorem act_plane (hb : Coefficient P B b) (pb : Tail.Pred F (readField b)) :
    ∀ᵐ z ∂planeNoise P, z.1 ∈ Ioo (0:ℝ) 1 →
      act B b z = Real.sqrt 2 * frame 1 (readField b) z := by
  let f (z : Ω × Plane) : ℝ × Ω × ℝ := (z.2.1,z.1,z.2.2)
  have mf : Measurable f := by unfold f; fun_prop
  have he : ∀ᵐ z ∂P.prod volume, (f z).1 ∈ Ioo (0:ℝ) 1 →
      act B b (f z) = Real.sqrt 2 * frame 1 (readField b) (f z) := by
    have hm : MeasurableSet {z : Ω × Plane | (f z).1 ∈ Ioo (0:ℝ) 1 →
        act B b (f z) = Real.sqrt 2 * frame 1 (readField b) (f z)} := by
      simp only [imp_iff_not_or]
      exact (mf.fst measurableSet_Ioo).compl.union
        (measurableSet_eq_fun ((act_meas B pb).comp mf)
          (measurable_const.mul ((window_pred 1 (show PredictableField F (readField b)
            from pb)).measurable_zeroExtend.comp mf)))
    apply (Measure.ae_prod_iff_ae_ae hm).mpr
    filter_upwards [act_ae hb] with ω hw
    rw [← Past.domain_vol] at hw
    filter_upwards [(ae_restrict_iff' Past.domain_meas).mp hw] with p hp
    intro ht
    have h : p.1 ∈ Ioo (0:ℝ) 1 := ht
    simp only [f,frame_value,ite_eq_left h,readField,Real.coe_toNNReal _ h.1.le,Prod.mk.eta]
    exact hp ⟨⟨h.1.le,h.2.le⟩,mem_univ _⟩
  exact (MeasurePreserving.symm (Scatter Ω) (scatter_preserves P)).quasiMeasurePreserving.ae
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae he)

def probeTest (n : ℕ) (p : Plane) (b X : Ω → Field) :=
  Tail.Scalar.test 0 1 (rawDriver (linearInput b X)) (probe n p)

omit m in
theorem probe_after (n : ℕ) (p : Plane) (b X : Ω → Field) (s : ℝ≥0) (ω : Ω) (y : ℝ)
    (hs : p.1.toNNReal < s) : probeTest n p b X s ω y = 0 := by
  simp [probeTest,Tail.Scalar.test,timeWindow,rawDriver,real_inner_smul_right,probe_late n hs]

theorem probe_clip (hb : Coefficient P B b) (pb : Tail.Pred F (readField b)) (X : Ω → Field)
    (τ : Ω → WithTop ℝ≥0) (n : ℕ) {p : Plane} (hp : p.1 ∈ Ioo (0:ℝ) 1) :
    (fun z => mean n p (fun q => lr 1 (act B b) (stopField τ (unitInput X)) q z))
    =ᵐ[planeNoise P] fun z => Real.sqrt 2 * clip τ (zeroExtendField (probeTest n p b X)) z := by
  filter_upwards [act_plane hb pb] with z hz
  simp only [mean,lr,integral_mul_const,← mul_assoc]
  by_cases ht : z.1 ∈ Ioo (0:ℝ) 1
  · have hs : z.1.toNNReal ∈ Ioc (0:ℝ≥0) 1 :=
      ⟨Real.toNNReal_pos.mpr ht.1,Real.toNNReal_le_iff_le_coe.mpr (by simpa using ht.2.le)⟩
    have he := probe_kernel n hp.2 z.1.toNNReal z.2.2
    rw [mean,Real.coe_toNNReal _ ht.1.le] at he
    simp only [← he,hz ht,frame_value,ite_eq_left ht,clip,zeroExtendField,
      ite_eq_left ht.1.le,probeTest,Tail.Scalar.test,timeWindow,ite_eq_left hs,rawDriver,
      real_inner_smul_right,linearInput,readField,Pi.mul_apply,unitInput,Theory12.window,stopField,
      Real.coe_toNNReal _ ht.1.le]
    split_ifs <;> ring
  · rw [frame_value,ite_eq_right ht]
    by_cases hs : p.1.toNNReal < z.1.toNNReal
    · have hzero : zeroExtendField (probeTest n p b X) z = 0 := by
        unfold zeroExtendField
        split
        · exact probe_after n p b X _ _ _ hs
        · rfl
      rw [Theory12.clip_zero hzero]
      simp
    · have hz' : ¬0 < z.1.toNNReal := by
        intro h
        have he := Real.toNNReal_pos.mp h
        have hh := NNReal.coe_le_coe.mpr (le_of_not_gt hs)
        rw [Real.coe_toNNReal _ hp.1.le,Real.coe_toNNReal _ he.le] at hh
        exact ht ⟨he,hh.trans_lt hp.2⟩
      simp [clip,hz']

end Unified.Local20.DC30
end
#check Unified.Local20.DC30.probe_clip
#print axioms Unified.Local20.DC30.probe_clip
