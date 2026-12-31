import Unified.Theory14.UsualFuture

open MeasureTheory ProbabilityTheory Set Unified.Stable Unified.Theory14.Dual
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory14.Source.Lift

variable {Ω : Type*} [m : MeasurableSpace Ω] {Q : Measure Ω}
    {D : Finset ℤ} {δ : Measure Raw} [SigmaFinite δ] {Y : Ω → Space D}
    {L : Model D} {T : ℝ≥0} {B : Set Raw}

theorem dt_singleton (T t : ℝ≥0) : dt T {t} = 0 := by
  rw [dt,Measure.map_apply measurable_real_toNNReal (measurableSet_singleton _),
    Measure.restrict_apply (measurable_real_toNNReal (measurableSet_singleton _))]
  refine measure_mono_null ?_ (measure_singleton (μ := (volume : Measure ℝ)) (t : ℝ))
  intro s hs
  change s = (t : ℝ)
  have h : s.toNNReal = t := hs.1
  exact (Real.coe_toNNReal s hs.2.1.le).symm.trans (congrArg NNReal.toReal h)

theorem intensity_no_fixed (L : Model D) (T t : ℝ≥0) :
    fullIntensity L T {p | p.1 = t} = 0 := by
  have he : {p : Raw | p.1 = t} = {t} ×ˢ (univ : Set (ℝ × ℝ)) := by ext; simp
  rw [he,fullIntensity,Measure.prod_prod,dt_singleton,zero_mul]

/-- The null event may depend on t. All sites and all real thresholds
are covered on that event, including the empty-lattice case. -/
theorem no_fixed (hy : MeasurePreserving Y Q (law D (fullIntensity L T))) (t : ℝ≥0) :
    ∀ᵐ ω ∂Q, ∀ i : ↥D, driver Y i.val ω {p | p.1 = t} = 0 :=
  ae_all_iff.mpr fun i => hy.quasiMeasurePreserving.ae
    (null_mass i (measurableSet_eq_fun measurable_fst measurable_const)
      (intensity_no_fixed L T t))

theorem lift_mean (hy : MeasurePreserving Y Q (law D δ)) (i : ↥D)
    (mb : MeasurableSet B) (fb : δ B ≠ ∞) :
    (∫⁻ ω, driver Y i.val ω B ∂Q) = δ B := by
  have h := lintegral_map (μ := Q) (eval_meas i mb) hy.measurable
  rw [hy.map_eq,mean i mb fb] at h
  exact h.symm

omit m in
theorem later_eval (Y : Ω → Space D) (i : ↥D) {s : ℝ≥0}
    (mb : MeasurableSet B) (hb : ∀ p ∈ B, s < p.1) :
    Measurable[later Y s] (fun ω => driver Y i.val ω B) := by
  have hs : B ⊆ (past s)ᶜ := fun p hp => (hb p hp).not_ge
  have he : (fun ω => driver Y i.val ω B) = fun ω => panel D (past s)ᶜ (Y ω) i B := by
    funext ω
    rw [driver,on_site i,panel,slice,Measure.restrict_apply mb,inter_eq_self_of_subset_left hs]
  rw [he]
  exact (Measure.measurable_coe mb).comp ((measurable_pi_apply i).comp (later_known Y s))

variable [IsProbabilityMeasure Q] [Q.IsComplete]

theorem mean_after (hy : MeasurePreserving Y Q (law D δ)) (i : ↥D) {s : ℝ≥0}
    {E : Set Ω} (he : MeasurableSet[usual Q (recorded hy.measurable) s] E)
    (mb : MeasurableSet B) (fb : δ B ≠ ∞) (hb : ∀ p ∈ B, s < p.1) :
    (∫⁻ ω, E.indicator (fun _ => (1 : ℝ≥0∞)) ω * driver Y i.val ω B ∂Q) = Q E * δ B := by
  have hs := (usual Q (recorded hy.measurable)).le s
  rw [lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace hs
    (later_le hy.measurable s) (right_future hy s) (measurable_const.indicator he)
    (later_eval Y i mb hb),lift_mean hy i mb fb,lintegral_indicator (hs _ he),
    setLIntegral_const,one_mul]

theorem mean_block (hy : MeasurePreserving Y Q (law D δ)) (hz : δ zeroTime = 0)
    (i : ↥D) {s : ℝ≥0} {E : Set Ω}
    (he : MeasurableSet[usual Q (recorded hy.measurable) s] E)
    (mb : MeasurableSet B) (fb : δ B ≠ ∞) (hb : ∀ p ∈ B, s < p.1 ∨ p.1 = 0) :
    (∫⁻ ω, E.indicator (fun _ => (1 : ℝ≥0∞)) ω * driver Y i.val ω B ∂Q) = Q E * δ B := by
  rw [remove_zero hz hb,← mean_after hy i he (mb.inter (past_meas s).compl)
    (ne_top_of_le_ne_top fb (measure_mono inter_subset_left)) (fun p h => lt_of_not_ge h.2)]
  apply lintegral_congr_ae
  filter_upwards [hy.quasiMeasurePreserving.ae (null_mass i zero_meas hz)] with ω h
  exact congrArg (E.indicator (fun _ => (1 : ℝ≥0∞)) ω * ·) (remove_zero h hb)

end Unified.Theory14.Source.Lift
