import Clock8
open CertSign Real MeasureTheory Set SHEUnified.R1 Filter
open scoped Topology ContDiff
noncomputable section
namespace Gen.Par
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
open Unified.Theory08
variable (P : Gen.Par)

-- Time transfer on a bounded interval. No differentiability of the drift is needed.
abbrev clockVol (T : ℝ) : Measure ℝ := volume.restrict (Ioc 0 T)

theorem time_transfer {T : ℝ} (hT : 0 ≤ T) (φ dφ E J : ℝ → ℝ) (c : ℝ)
    (d : ∀ u ∈ Icc 0 T, HasDerivAt φ (dφ u) u) (z0 : φ 0 = 0) (zt : φ T = 0)
    (hi : Integrable dφ (clockVol T)) (hj : Integrable J (clockVol T))
    (st : ∀ u ∈ Ioc 0 T, E u = c + ∫ r in Ioc 0 u, J r) :
    (∫ t, dφ t * E t ∂clockVol T) = -(∫ t, φ t * J t ∂clockVol T) := by
  let μ := clockVol T
  let V := fun (t r : ℝ) => if r < t then dφ t * J r else 0
  have hV : Integrable (Function.uncurry V) (μ.prod μ) := by
    have he : Function.uncurry V =
        {p : ℝ × ℝ | p.2 < p.1}.indicator (fun p => dφ p.1 * J p.2) := by
      funext p
      simp [Function.uncurry,V,Set.indicator]
    rw [he]
    exact (hi.mul_prod hj).indicator (measurableSet_lt measurable_snd measurable_fst)
  have ftc (r : ℝ) (hr : r ∈ Icc 0 T) :
      (∫ t in Ioc r T, dφ t) = -φ r := by
    have hd : ∀ t ∈ uIcc r T, HasDerivAt φ (dφ t) t := by
      rw [uIcc_of_le hr.2]
      exact fun t ht => d t ⟨hr.1.trans ht.1,ht.2⟩
    have hint : IntervalIntegrable dφ volume r T :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.2).mpr
        ((show IntegrableOn dφ (Ioc 0 T) volume from hi).mono_set
          (fun _ ht => ⟨hr.1.trans_lt ht.1,ht.2⟩))
    rw [← intervalIntegral.integral_of_le hr.2,intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint,
      zt,zero_sub]
  have e1 : (fun t => dφ t * E t) =ᵐ[μ] fun t => dφ t*c + ∫ r, V t r ∂μ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have he : V t = (Iio t).indicator (fun r => dφ t * J r) := by
      funext r
      simp [V,Set.indicator]
    have eq : Iio t ∩ Ioc 0 T = Ioo 0 t := by
      ext r
      simp only [mem_inter_iff,mem_Iio,mem_Ioc,mem_Ioo]
      exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.le.trans ht.2⟩⟩
    rw [st t ht,he,integral_indicator measurableSet_Iio]
    unfold μ clockVol
    rw [Measure.restrict_restrict measurableSet_Iio,eq,integral_const_mul,integral_Ioc_eq_integral_Ioo,mul_add]
  have e2 : (fun r => ∫ t, V t r ∂μ) =ᵐ[μ] fun r => -(φ r * J r) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have he : (fun t => V t r) = (Ioi r).indicator (fun t => dφ t * J r) := by
      funext t
      simp [V,Set.indicator]
    have eq : Ioi r ∩ Ioc 0 T = Ioc r T := by
      ext t
      simp only [mem_inter_iff,mem_Ioi,mem_Ioc]
      exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hr.1.trans h.1,h.2⟩⟩
    rw [he,integral_indicator measurableSet_Ioi]
    unfold μ clockVol
    rw [Measure.restrict_restrict measurableSet_Ioi,eq,integral_mul_const,ftc r ⟨hr.1.le,hr.2⟩,neg_mul]
  have hc : (∫ t, dφ t ∂μ) = 0 := by
    simpa [μ,clockVol,z0] using ftc 0 ⟨le_rfl,hT⟩
  have il : Integrable (fun t => ∫ r, V t r ∂μ) μ := hV.integral_prod_left
  rw [integral_congr_ae e1,integral_add (hi.mul_const c) il,
    integral_mul_const,hc,zero_mul,zero_add,integral_integral_swap (f := V) hV,
    integral_congr_ae e2,integral_neg]
#print axioms time_transfer
end Gen.Par