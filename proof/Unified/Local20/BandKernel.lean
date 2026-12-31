import Unified.Local20.BandVector
import Unified.Duhamel

/-! Positive damped kernels on the unit slab. The kernel mass deficit
is strictly positive even for arbitrarily large damping. -/
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal Topology InnerProductSpace
noncomputable section
namespace Unified.Local20.Band
open Unified.Stable
open scoped Unified.Conv
def tau (x : Plane) := max x.1 0
def K (c : ℝ) (x y : Plane) :=
  if tau x < y.1 then Real.exp (-c * (y.1 - tau x)) *
    heatKernel (y.1-tau x) (x.2-y.2) else 0

theorem K_meas (c : ℝ) : Measurable (Function.uncurry (K c)) := by
  have ht : Measurable (fun z : Plane × Plane => tau z.1) := measurable_fst.fst.max measurable_const
  exact Measurable.ite (measurableSet_lt ht measurable_snd.fst)
    ((Real.measurable_exp.comp (measurable_const.mul (measurable_snd.fst.sub ht))).mul
      (measurable_heat.comp ((measurable_snd.fst.sub ht).prodMk
        (measurable_fst.snd.sub measurable_snd.snd)))) measurable_const

theorem K_nn (c : ℝ) (x y : Plane) : 0 ≤ K c x y := by
  unfold K
  split
  · exact mul_nonneg (Real.exp_pos _).le (heatKernel_nonneg _ _)
  · exact le_rfl

theorem open_slab : slab = (volume.restrict (Ioo (0:ℝ) 1)).prod volume := by
  rw [slab_eq,Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]

variable {c : ℝ}
theorem K_slice (c : ℝ) (x : Plane) (t : ℝ) :
    (∫ y : ℝ, K c x (t,y)) =
      (Ioi (tau x)).indicator (fun s => Real.exp (-c * (s-tau x))) t := by
  by_cases ht : tau x < t
  · simp only [K,ht,ite_true,integral_const_mul,integral_heatKernel_sub (sub_pos.mpr ht),
      mul_one,indicator_of_mem (show t ∈ Ioi (tau x) from ht)]
  · simp [K,ht]

theorem K_int (c : ℝ) (x : Plane) : Integrable (K c x) slab := by
  rw [open_slab]
  have hm : Measurable (K c x) := (K_meas c).comp measurable_prodMk_left
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  constructor
  · filter_upwards with t
    by_cases h : tau x < t
    · simp only [K,h,ite_true]
      exact (integrable_heatKernel_sub (sub_pos.mpr h) x.2).const_mul _
    · simp [K,h]
  · simp only [Real.norm_of_nonneg (K_nn _ _ _),K_slice]
    have hi : IntegrableOn (fun t => Real.exp (-c * (t-tau x))) (Ioo (0:ℝ) 1) :=
      (show Continuous (fun t => Real.exp (-c * (t-tau x))) by fun_prop).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    exact hi.integrable.indicator measurableSet_Ioi

theorem K_mass (c : ℝ) (x : Plane) :
    (∫ y, K c x y ∂slab) = ∫ s in Ioo (tau x) 1, Real.exp (-c*(s-tau x)) := by
  have hi := K_int c x
  rw [open_slab] at hi ⊢
  rw [integral_prod _ hi]
  simp_rw [K_slice]
  rw [setIntegral_indicator measurableSet_Ioi,Ioo_inter_Ioi,max_eq_right
    (show 0 ≤ tau x from le_max_right _ _)]

theorem K_le (hc : 0 ≤ c) (x : Plane) : (∫ y, K c x y ∂slab) ≤ 1 := by
  rw [K_mass]
  by_cases h : tau x < 1
  · refine (setIntegral_mono_on (μ := volume)
      ((show Continuous (fun t => Real.exp (-c*(t-tau x))) by fun_prop).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self) (integrableOn_const (measure_Ioo_lt_top.ne)) measurableSet_Ioo
      (g := fun _ => (1:ℝ)) (fun t ht => Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) (sub_nonneg.mpr ht.1.le)))).trans ?_
    rw [setIntegral_const,smul_eq_mul,mul_one,Real.volume_real_Ioo_of_le h.le]
    exact sub_le_self _ (le_max_right _ _)
  · simp [Ioo_eq_empty_of_le (not_lt.mp h)]

def mass (c : ℝ) (x : Plane) := c * ∫ y, K c x y ∂slab

theorem mass_meas (c : ℝ) : Measurable (mass c) :=
  measurable_const.mul ((K_meas c).stronglyMeasurable.integral_prod_right' (ν := slab)).measurable

theorem mass_bounds (hc : 0 ≤ c) (x : Plane) : 0 ≤ mass c x ∧ mass c x < 1 := by
  refine ⟨mul_nonneg hc (integral_nonneg (K_nn c x)),?_⟩
  rw [mass,K_mass]
  by_cases h : tau x ≤ 1
  · rw [Absorption.exp_weight_integral c h]
    exact sub_lt_self _ (Real.exp_pos _)
  · simp [Ioo_eq_empty_of_le (not_le.mp h).le]

end Unified.Local20.Band

#check Unified.Local20.Band.mass_bounds
#print axioms Unified.Local20.Band.K_int
#print axioms Unified.Local20.Band.K_le
#print axioms Unified.Local20.Band.mass_bounds
