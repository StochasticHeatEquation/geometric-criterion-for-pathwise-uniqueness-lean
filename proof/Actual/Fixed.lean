import Actual.Before
open MeasureTheory Set Filter SheTheorem Unified Unified.Mild Unified.Stable Unified.Gaussian
  SHEClosed.Joint SHEClosed.Conditional
open scoped ENNReal NNReal Topology CompactlySupported
noncomputable section
namespace SHEClosed.Actual
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {u : Paths.Field Ω} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    {α : Stable.Index} {D : Stable.MarkedPRM α P F}
    {γ : ℝ} {T : ℝ≥0} {M : ℝ≥0 → Ω → ℝ}

/-- Remove a deterministic time fibre without changing the integral.
The resulting integrand vanishes at and after the endpoint. -/
theorem jump_left {g : Ω × Point → ℝ} (hi : Compensated D g M) (ht : 0 < T) :
    ∀ᵐ ω ∂P, Tendsto (fun s => M s ω) (𝓝[<] T) (𝓝 (M T ω)) := by
  let f := fun z : Ω × Point => if z.2.1 < T then g z else 0
  have hp : MarkedPredictable F f := by
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    have h : Measurable (fun p : ℝ≥0 × Ω => p.1) := SheTheorem.Picard.predictable_time (F:=F)
    exact Measurable.ite (measurableSet_lt (h.comp measurable_fst) measurable_const) hi.predictable
      measurable_const
  have he : (fun z : Ω × Point => if z.2.1 ≤ T then g z else 0) =ᵐ[P.prod (intensity α)] f := by
    have h : ∀ᵐ p ∂intensity α, p.1 ≠ T := ae_iff.mpr (by simpa using time_fibre_null α T)
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae h] with z hz
    exact if_congr (show z.2.1 ≤ T ↔ z.2.1 < T from ⟨fun h => h.lt_of_ne hz, fun h => h.le⟩) rfl rfl
  have hs := (stop_jump hi T).congr_field hp he
  obtain ⟨I,hI,_,_,hc⟩ := (D.exists_compensated_iff hp).mpr hs.localCost
  have hl := jump_no_fixed hI hc ht (fun z hz => ite_eq_right (not_lt.mpr hz))
  filter_upwards [hl,hI.unique hs] with ω hw he'
  rw [he' T,min_self] at hw
  refine hw.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s h using
    (he' s).trans (by rw [min_eq_right (mem_Iio.mp h).le])

omit [IsProbabilityMeasure P] in
theorem drift_left {g : ℝ → ℝ} (hi : IntegrableOn g (Ioc (0:ℝ) T)) :
    Tendsto (fun r : ℝ≥0 => ∫ s in Ioc (0:ℝ) r, g s) (𝓝[<] T)
      (𝓝 (∫ s in Ioc (0:ℝ) T, g s)) := by
  rw [← integrableOn_Icc_iff_integrableOn_Ioc] at hi
  have hv := intervalIntegral.continuousOn_primitive hi (T:ℝ) (right_mem_Icc.mpr T.val_nonneg)
  have hl : Tendsto (fun r : ℝ≥0 => (r:ℝ)) (𝓝[<] T) (𝓝[Icc 0 (T:ℝ)] (T:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨NNReal.continuous_coe.continuousWithinAt,?_⟩
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact ⟨r.val_nonneg,NNReal.coe_le_coe.mpr (mem_Iio.mp hr).le⟩
  simpa only [Function.comp_def,intervalIntegral.integral_of_le (NNReal.coe_nonneg _)] using hv.tendsto.comp hl

theorem stable_left_test (h : Stable.LocalWeakSolution D γ μ X u) (ht : 0 < T)
    (f : ℝ → ℝ) (hf : IsTest f) :
    ∀ᵐ ω ∂P, Tendsto (fun s => pair (X s ω) f) (𝓝[<] T) (𝓝 (pair (X T ω) f)) := by
  obtain ⟨_,I,hi,he⟩ := h.equation f hf
  filter_upwards [he,jump_left hi ht] with ω hw hl
  rw [(hw T).2.2.2]
  exact (((drift_left (hw T).2.2.1).const_mul _).const_add _ |>.add hl).congr fun s =>
    (hw s).2.2.2.symm

theorem stable_left (h : Stable.LocalWeakSolution D γ μ X u) (ht : 0 < T) :
    ∀ᵐ ω ∂P, Tendsto (fun s => X s ω) (𝓝[<] T) (𝓝 (X T ω)) := by
  obtain ⟨f,hf,hd⟩ := smooth_dense
  have := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
  filter_upwards [h.paths.cadlag,ae_all_iff.mpr fun n =>
    stable_left_test h ht (f n) ⟨hd n,(f n).hasCompactSupport⟩] with ω hw he
  obtain ⟨ν,hν⟩ := hw.tendsto_nhdsLT T
  have hh : ν = X T ω := hf.separates _ _ fun n =>
    tendsto_nhds_unique (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hν
      (f n).toBoundedContinuousFunction) (he n)
  exact hh ▸ hν

end SHEClosed.Actual
