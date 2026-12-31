import Unified.DotTakeover.Halfline.HalflineMarkedRate
open Filter Set MeasureTheory Unified Unified.Absorption SheTheorem
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEClosed.Actual.Takeover.Halfline
open Group15V2.Halfline Stable Driven
def pulseAt (C a A r : ℝ) := if a < r then Real.exp (-C*(r-a))*A else 0
theorem pulseAt_integrable (C a A t : ℝ) : IntegrableOn (pulseAt C a A) (Ioo 0 t) := by
  have h : IntegrableOn (fun r => Real.exp (-C*(r-a))*A) (Ioo 0 t) :=
    (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self
  exact h.indicator (measurableSet_Ioi (a:=a))

theorem pulseAt_remove (C a A t : ℝ) (ha : 0 ≤ a) :
    pulseAt C a A t + C * ∫ r in Ioo 0 t, pulseAt C a A r = if a < t then A else 0 := by
  by_cases hat : a < t
  · have h (r : ℝ) : HasDerivAt (fun u => -(Real.exp (-C*(u-a))*A))
      (C*(Real.exp (-C*(r-a))*A)) r := by
      convert (((((hasDerivAt_id' r).sub_const a).const_mul (-C)).exp).mul_const A).neg using 1
      ring
    rw [pulseAt,if_pos hat,← integral_const_mul]
    have e : (∫ r in Ioo 0 t, C * pulseAt C a A r) = ∫ r in Ioo a t, C*(Real.exp (-C*(r-a))*A) := by
      rw [← integral_indicator measurableSet_Ioo,← integral_indicator measurableSet_Ioo]
      apply integral_congr_ae
      filter_upwards with r
      by_cases h1 : a < r
      · by_cases h2 : r < t
        · have hr : 0 < r := ha.trans_lt h1
          simp [pulseAt,indicator_of_mem,show r ∈ Ioo (0:ℝ) t from ⟨hr,h2⟩,
            show r ∈ Ioo a t from ⟨h1,h2⟩,h1]
        · simp [pulseAt,Set.indicator,h2]
      · simp [pulseAt,Set.indicator,h1]
    rw [e,setIntegral_congr_set Ioo_ae_eq_Ioc,← intervalIntegral.integral_of_le hat.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => h r)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp [hat]
  · rw [pulseAt,if_neg hat,if_neg hat]
    have h : (∫ r in Ioo 0 t, pulseAt C a A r) = 0 := by
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro r hr
      have hn : ¬ a < r := not_lt.mpr (hr.2.le.trans (le_of_not_gt hat))
      simp [pulseAt,hn]
    rw [h,mul_zero,add_zero]

theorem temporal_seed_integrable {ι : Type*} (s : Finset ι) (a A : ι → ℝ) (C t : ℝ) :
    IntegrableOn (fun r => ∑ j ∈ s, pulseAt C (a j) (A j) r) (Ioo 0 t) :=
  integrable_finsetSum s (fun i _ => pulseAt_integrable C (a i) (A i) t)

theorem temporal_seed_remove {ι : Type*} (s : Finset ι) (a A : ι → ℝ) (C t : ℝ) (ha : ∀ i, 0 ≤ a i) :
    (∑ j ∈ s, pulseAt C (a j) (A j) t) +
      C * (∫ r in Ioo 0 t, ∑ j ∈ s, pulseAt C (a j) (A j) r) =
      ∑ j ∈ s, if a j < t then A j else 0 := by
  rw [integral_finsetSum s (fun i _ => pulseAt_integrable C (a i) (A i) t),
    Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact pulseAt_remove C _ _ _ (ha i)

#print axioms pulseAt_remove
#print axioms temporal_seed_remove
end SHEClosed.Actual.Takeover.Halfline
