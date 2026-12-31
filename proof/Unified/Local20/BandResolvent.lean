import Unified.Local20.BandKernel

/-! Damped heat resolvent on bounded measurable tests, including
randomly chosen tests after fixing a sample path. -/
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal Topology InnerProductSpace
noncomputable section
namespace Unified.Local20.Band
open Unified.Stable
open scoped Unified.Conv

variable {c : ℝ}

theorem exp_back (c : ℝ) {r t : ℝ} (h : r ≤ t) :
    c * (∫ s in Ioo r t, Real.exp (-c * (t-s))) = 1 - Real.exp (-c * (t-r)) := by
  have hd (s : ℝ) : HasDerivAt (fun u => Real.exp (-c * (t-u)))
      (c * Real.exp (-c * (t-s))) s := by
    convert (((hasDerivAt_id' s).const_sub t).const_mul (-c)).exp using 1
    ring
  rw [← integral_const_mul,setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le h,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp

theorem chain (x y : Plane) (hy : y.1 ∈ Ioo (0:ℝ) 1)
    (h : Integrable (fun z => K 0 x z * K c z y) slab) :
    c * (∫ z, K 0 x z * K c z y ∂slab) = K 0 x y - K c x y := by
  have he : (∫ z, K 0 x z * K c z y ∂slab) =
      (∫ s in Ioo (tau x) y.1, Real.exp (-c * (y.1-s))) *
        heatKernel (y.1-tau x) (x.2-y.2) := by
    rw [open_slab] at h ⊢
    rw [integral_prod _ h,← integral_mul_const]
    have hs : Ioo (0:ℝ) 1 ∩ Ioo (tau x) y.1 = Ioo (tau x) y.1 :=
      inter_eq_self_of_subset_right (Ioo_subset_Ioo (le_max_right _ _) hy.2.le)
    rw [← hs,← setIntegral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hst
    have ht (z : ℝ) : tau (s,z) = s := max_eq_left hst.1.le
    by_cases ha : tau x < s
    · by_cases hb : s < y.1
      · rw [indicator_of_mem (show s ∈ Ioo (tau x) y.1 from ⟨ha,hb⟩)]
        simp only [K,ht,ha,hb,ite_true,neg_zero,zero_mul,Real.exp_zero,one_mul]
        simp_rw [mul_left_comm (heatKernel (s-tau x) _) (Real.exp _)]
        rw [integral_const_mul,integral_heatKernel_mul_heatKernel (sub_pos.mpr ha) (sub_pos.mpr hb),
          show s-tau x + (y.1-s) = y.1-tau x by ring]
      · simp [K,ht,hb,ha]
    · simp [K,ha]
  rw [he,← mul_assoc]
  by_cases ha : tau x < y.1
  · rw [exp_back _ ha.le]
    simp [K,ha,sub_mul]
  · simp [K,ha]

def J (c : ℝ) (f : Field) (x : Plane) := ∫ y, K c x y * f y ∂slab

variable {f : Field}

theorem J_meas (c : ℝ) (hf : Measurable f) : Measurable (J c f) :=
  (((K_meas c).mul (hf.comp measurable_snd)).stronglyMeasurable.integral_prod_right'
    (ν := slab)).measurable

theorem test_bounds (hc : 0 ≤ c) (hf : Measurable f) (hb : ∀ y, f y ∈ Icc (0:ℝ) 1) (x : Plane) :
    0 ≤ J c f x ∧ c * J c f x ≤ mass c x := by
  refine ⟨integral_nonneg fun y => mul_nonneg (K_nn _ _ _) (hb y).1,
    mul_le_mul_of_nonneg_left ?_ hc⟩
  refine integral_mono ((K_int c x).mul_bdd (c := 1) hf.aestronglyMeasurable
    (ae_of_all _ fun y => ?_)) (K_int c x) (fun y => mul_le_of_le_one_right (K_nn _ _ _) (hb y).2)
  exact (Real.norm_of_nonneg (hb y).1).trans_le (hb y).2

theorem resolvent (hc : 0 ≤ c) (hf : Measurable f) (hb : ∀ y, f y ∈ Icc (0:ℝ) 1) (x : Plane) :
    J 0 (fun z => f z - c * J c f z) x = J c f x := by
  have hf' (y) : ‖f y‖ ≤ 1 := (Real.norm_of_nonneg (hb y).1).trans_le (hb y).2
  have hi : Integrable (fun p : Plane × Plane => K 0 x p.1 * K c p.1 p.2)
      (slab.prod slab) := by
    have hm : Measurable (K 0 x) := (K_meas 0).comp measurable_prodMk_left
    have hm' : Measurable (fun p : Plane × Plane => K 0 x p.1 * K c p.1 p.2) :=
      (hm.comp measurable_fst).mul (K_meas c)
    apply (integrable_prod_iff hm'.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ fun z => (K_int c z).const_mul (K 0 x z),?_⟩
    simp only [Real.norm_of_nonneg (mul_nonneg (K_nn _ _ _) (K_nn _ _ _)),integral_const_mul]
    refine (K_int 0 x).mul_bdd (c := 1) ((K_meas c).stronglyMeasurable.integral_prod_right'
      (ν := slab)).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    exact (Real.norm_of_nonneg (integral_nonneg (K_nn c z))).trans_le (K_le hc z)
  have hp := hi.mul_bdd (hf.comp measurable_snd).aestronglyMeasurable
    (ae_of_all _ fun z => hf' z.2)
  have hv (z) : K 0 x z * J c f z = ∫ y, K 0 x z * K c z y * f y ∂slab := by
    simp only [J,← integral_const_mul,mul_assoc]
  have hv' : Integrable (fun z => K 0 x z * J c f z) slab := by
    simp_rw [hv]
    exact hp.integral_prod_left
  have ht : c * J 0 (J c f) x = J 0 f x - J c f x := by
    unfold J
    change c * (∫ z, K 0 x z * J c f z ∂slab) = _
    simp_rw [hv]
    rw [integral_integral_swap (f := fun z y => K 0 x z * K c z y * f y) hp,← integral_const_mul,
      ← integral_sub ((K_int 0 x).mul_bdd hf.aestronglyMeasurable (ae_of_all _ hf'))
        ((K_int c x).mul_bdd hf.aestronglyMeasurable (ae_of_all _ hf'))]
    apply integral_congr_ae
    filter_upwards [slab_interior,hi.prod_left_ae] with y hy h
    rw [integral_mul_const,← mul_assoc,chain x y hy h,sub_mul]
  unfold J at *
  simp_rw [mul_sub,mul_left_comm (K 0 x _) c]
  rw [integral_sub ((K_int 0 x).mul_bdd hf.aestronglyMeasurable (ae_of_all _ hf'))
    (hv'.const_mul c),integral_const_mul,ht]
  ring

end Unified.Local20.Band

#check Unified.Local20.Band.resolvent
#print axioms Unified.Local20.Band.chain
#print axioms Unified.Local20.Band.resolvent
