import Actual.Pulse
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEClosed.Actual.Limit
open SheTheorem Stable
open scoped CompactlySupported
variable {ι : Type*} [MeasurableSpace ι] {ν : Measure ι} [SFinite ν] (S : Pulse ν)
    {t : ℝ}

omit [SFinite ν] in
theorem signal_meas (f : ℝ →ᵇ ℝ) :
    Measurable (Function.uncurry (signal S f)) := by
  have hs : Measurable (fun z : ℝ × ι => (S.s z.2:ℝ)) :=
    NNReal.continuous_coe.measurable.comp (S.time.comp measurable_snd)
  exact (((heat_cont f).measurable.comp ((measurable_fst.sub hs).prodMk
    (S.site.comp measurable_snd))).mul (S.weight.comp measurable_snd)).indicator
      (measurableSet_le hs measurable_fst)

omit [SFinite ν] in
theorem signal_bound (f : ℝ →ᵇ ℝ) (t : ℝ) (z : ι) :
    ‖signal S f t z‖ ≤ ‖f‖ * ‖S.w z‖ := by
  by_cases ht : (S.s z : ℝ) ≤ t
  · rw [signal, indicator_of_mem (mem_Ici.mpr ht),norm_mul]
    exact mul_le_mul_of_nonneg_right (heat_bound f _ _) (norm_nonneg _)
  · simp only [signal,indicator_of_notMem (mt mem_Ici.mp ht),norm_zero]
    positivity

omit [SFinite ν] in
theorem signal_int (f : ℝ →ᵇ ℝ) (t : ℝ) : Integrable (signal S f t) ν :=
  (S.finite.norm.const_mul ‖f‖).mono' ((signal_meas S f).comp
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable (ae_of_all _ (signal_bound S f t))

theorem signal_prod (f : ℝ →ᵇ ℝ) (t : ℝ) :
    Integrable (Function.uncurry (signal S f)) ((volume.restrict (Ioc 0 t)).prod ν) :=
  ((S.finite.norm.const_mul ‖f‖).comp_snd _).mono' (signal_meas S f).aestronglyMeasurable
    (ae_of_all _ fun z => signal_bound S f z.1 z.2)

theorem response_int (f : ℝ →ᵇ ℝ) (t : ℝ) :
    IntegrableOn (response S f) (Ioc 0 t) volume :=
  (signal_prod S f t).integral_prod_left

variable {f : C_c(ℝ,ℝ)}

omit [SFinite ν] in
theorem pulse_step (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) (t : ℝ) (z : ι) :
    signal S f.toBoundedContinuousFunction t z -
      1/2 * (∫ s in Ioc 0 t, signal S (second f hf) s z) =
      (Ici (S.s z : ℝ)).indicator (fun _ => f (S.y z) * S.w z) t := by
  simp only [signal,setIntegral_indicator measurableSet_Ici,
    setIntegral_congr_set (ae_eq_set_inter (show Ioc (0:ℝ) t =ᵐ[volume] Ioc 0 t from .refl _ _)
      Ioi_ae_eq_Ici.symm),Ioc_inter_Ioi,max_eq_right (show 0 ≤ (S.s z:ℝ) from (S.s z).val_nonneg)]
  by_cases ht : (S.s z:ℝ) ≤ t
  · rw [indicator_of_mem (mem_Ici.mpr ht),indicator_of_mem (mem_Ici.mpr ht),heat_step hf ht,
      integral_mul_const]
    ring
  · simp [ht, Ioc_eq_empty_of_le (le_of_not_ge ht)]

theorem response_step (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) (t : ℝ) :
    response S f.toBoundedContinuousFunction t =
      accumulated S f.toBoundedContinuousFunction t +
        1/2 * ∫ s in Ioc 0 t, response S (second f hf) s := by
  have hi := signal_prod S (second f hf) t
  unfold response accumulated
  apply sub_eq_iff_eq_add.mp
  rw [integral_integral_swap hi,← integral_const_mul]
  refine (integral_sub (signal_int S f.toBoundedContinuousFunction t)
    (hi.integral_prod_right.const_mul (1/2:ℝ))).symm.trans ?_
  exact integral_congr_ae (ae_of_all _ (pulse_step S hf t))

end SHEClosed.Actual.Limit
