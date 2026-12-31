import G19RotValue
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild
open SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open SHEClosed.Actual.Tight SHEClosed.Actual.PathSpace SHEClosed.Actual.Inclusion
open SheTheorem Unified.Stable
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEUnified.Group19.Triangle
open Unified.Gaussian.WalshExp Theory05.Levy
open Theory05.Walsh (mask mask_pred Global)
open Theory05.Walsh.Noise (global_mask After EventLaw)
open scoped symmDiff
universe w
variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W B : WhiteNoise P F}
    {s t : ℝ≥0} {n : ℕ}
variable {r z H K : Scalar Ω}

theorem rot_integral_event (W : WhiteNoise P F) (ph : PredictableField F H) (lh : Global P H)
    (pk : PredictableField F K) (lk : Global P K) {A : Set Ω} (hA : MeasurableSet[F s] A)
    (he : ∀ w, ∀ t ≤ s, ∀ x, H t w x = K t w x)
    (ha : ∀ w ∈ A, ∀ t, s < t → ∀ x, H t w x = K t w x) :
    ∀ᵐ w ∂P, w ∈ A → predictableIntegral W ph lh w = predictableIntegral W pk lk w := by
  have hpast : integralUpTo W ph lh s = integralUpTo W pk lk s := by
    unfold integralUpTo predictableIntegral
    apply congrArg (closureIntegral W)
    apply Subtype.ext
    refine MemLp.toLp_congr (timeWindow_memLp lh 0 s) (timeWindow_memLp lk 0 s) ?_
    refine ae_of_all _ fun p => ?_
    by_cases ht : p.1.toNNReal ∈ Ioc 0 s
    · simp only [zeroExtendField,timeWindow,ite_eq_left ht,he _ _ ht.2]
    simp only [zeroExtendField,timeWindow,ite_eq_right ht]
  obtain ⟨j,hj,hH⟩ := (tendstoInMeasure_of_tendsto_Lp
    (Shift.Transport.upto_limit W ph lh)).exists_seq_tendsto_ae
  obtain ⟨k,hk,hK⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((Shift.Transport.upto_limit W pk lk).comp hj.tendsto_atTop)).exists_seq_tendsto_ae
  have h (n : ℕ) : ∀ᵐ w ∂P, w ∈ A → s ≤ (n:ℝ≥0) →
      integralUpTo W ph lh n w = integralUpTo W pk lk n w := by
    by_cases hn : s ≤ (n:ℝ≥0)
    · filter_upwards [integralUpTo_sub_congr_event W ph lh pk lk hn hA
        (fun w hw t ht x => ha w hw t ht.1 x)] with w hw hwa _
      have hx := hw hwa
      rw [hpast] at hx
      exact sub_left_inj.mp hx
    exact ae_of_all _ fun _ _ h' => (hn h').elim
  filter_upwards [hH,hK,ae_all_iff.mpr h] with w hw hw' hh hwa
  have hu : Tendsto (fun n => (j (k n) : ℝ≥0)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (hj.tendsto_atTop.comp hk.tendsto_atTop)
  refine tendsto_nhds_unique ((hw.comp hk.tendsto_atTop).congr' ?_) hw'
  filter_upwards [hu.eventually (eventually_ge_atTop s)] with n hn
  exact hh _ hwa hn

theorem rotHalf_event (W : WhiteNoise P F) (hr : RotWeight F r) (hz : RotWeight F z)
    {A : Set Ω} (hA : MeasurableSet[F s] A) (D : NoiseSet) (hD : After s D)
    (ha : ∀ w ∈ A, ∀ t, s < t → ∀ x, r t w x = z t w x) :
    ∀ᵐ w ∂P, w ∈ A → rotHalf W hr D w = rotHalf W hz D w := by
  refine rot_integral_event W (rotMul_pred (mask_pred F D) hr)
    (rotMul_mem (mask_pred F D) (global_mask P D) hr)
    (rotMul_pred (mask_pred F D) hz)
    (rotMul_mem (mask_pred F D) (global_mask P D) hz) hA ?_ ?_
  · intro w t ht x
    have ho : ((t:ℝ),x) ∉ D.carrier := fun h => (hD _ h).not_ge (NNReal.coe_le_coe.mpr ht)
    simp [rotMul,mask,ho]
  intro w hw t ht x
  rw [rotMul,rotMul,ha w hw t ht x]

end SHEUnified.Group19.Triangle
end

#check @SHEUnified.Group19.Triangle.rot_integral_event
#print axioms SHEUnified.Group19.Triangle.rot_integral_event
#check @SHEUnified.Group19.Triangle.rotHalf_event
#print axioms SHEUnified.Group19.Triangle.rotHalf_event

