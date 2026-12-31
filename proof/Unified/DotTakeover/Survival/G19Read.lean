import Unified.DotTakeover.Survival.G19Interval

open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified CriticalGeometry
open scoped NNReal ENNReal Topology

noncomputable section
namespace SHEUnified.Group19
universe v

open scoped Pointwise
open Unified.Theory03 Unified.Theory03.Forward
local notation "FM" => FiniteMeasure ℝ

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FM} {s t r R : ℝ}
    {J A : Set ℝ}

def endRead (X : Paths.Process Ω) (t : ℝ) (A : Set ℝ) (w : Ω) :=
  (X t.toNNReal w).toMeasure.real A

def heatAt (X : Paths.Process Ω) (t : ℝ) (A : Set ℝ) (s : ℝ) (w : Ω) :=
  gapPair (X s.toNNReal w) (t-s) A

theorem heat_pair (ν : FM) (hr : 0 < r) (A : Set ℝ) :
    Local18.heatRead A r ν = gapPair ν r A := Local18.heatRead_pair A hr ν

theorem pair_meas (hr : 0 < r) (A : Set ℝ) :
    Measurable (fun ν : FM => gapPair ν r A) := by
  simp_rw [← heat_pair _ hr A]
  exact Local18.heatRead_meas _ _

theorem end_meas (ad : Adapted F X) (ha : MeasurableSet A) (t : ℝ) :
    Measurable (endRead X t A) :=
  ((Measure.measurable_coe ha).comp (measurable_subtypeVal.comp ad.measurable)).ennreal_toReal

/-- First moments on the original basis, including every past event. -/
structure ReadingLaw (P : Measure Ω) (F : Filtration ℝ≥0 m) (X : Paths.Process Ω)
    (μ : FM) : Prop where
  ad : Adapted F X
  seed : ∀ t : ℝ, 0 < t → ∀ A : Set ℝ,
    ∀ᵐ w ∂P, gapPair (X 0 w) t A = gapPair μ t A
  terminal : ∀ t : ℝ, 0 < t → ∀ A : Set ℝ, MeasurableSet A → Integrable (endRead X t A) P
  current : ∀ s t : ℝ, 0 ≤ s → s < t → ∀ A : Set ℝ, MeasurableSet A →
    Integrable (heatAt X t A s) P
  mean : ∀ s t : ℝ, 0 ≤ s → s < t → ∀ A : Set ℝ, MeasurableSet A →
    ∀ E : Set Ω, MeasurableSet[F s.toNNReal] E →
    (∫ w in E, heatAt X t A s w ∂P) = ∫ w in E, endRead X t A w ∂P

open Unified.Shift Unified.Shift.Endpoint Unified.HeatStart

theorem smooth_identity (ad : Adapted F X) (mean : backwardHeat P F X)
    (hs : 0 ≤ s) (hst : s < t) (hr : 0 < r) (A : Set ℝ)
    {E : Set Ω} (me : MeasurableSet[F s.toNNReal] E) :
    (∫ w in E, Local18.heatRead A (t-s+r) (X s.toNNReal w) ∂P) =
      ∫ w in E, Local18.heatRead A r (X t.toNNReal w) ∂P := by
  have hd := sub_pos.mpr hst
  have hp := add_pos hd hr
  have lin : (∫⁻ w in E, ENNReal.ofReal (Local18.heatRead A (t-s+r) (X s.toNNReal w)) ∂P) =
      ∫⁻ w in E, ENNReal.ofReal (Local18.heatRead A r (X t.toNNReal w)) ∂P := by
    rw [Local18.read_expectation ad.measurable hp, Local18.read_expectation ad.measurable hr]
    apply lintegral_congr
    intro x
    obtain ⟨i,e⟩ := mean s (t-s) r x hs hd hr
    rw [show s+(t-s)=t by ring] at i e
    have ie : Integrable (fun w => evolve (X s.toNNReal w) (t-s+r) x) P :=
      integrable_condExp.congr e
    rw [← ofReal_integral_eq_lintegral_ofReal ie.integrableOn
        (ae_of_all _ fun _ => nonneg _ _ _),
      ← ofReal_integral_eq_lintegral_ofReal i.integrableOn (ae_of_all _ fun _ => nonneg _ _ _),
      ← integral_congr_ae (ae_restrict_of_ae e), setIntegral_condExp (F.le _) i me]
  rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun w => (Local18.heatRead_bound A hp (X s.toNNReal w)).1)
      ((Local18.heatRead_meas A _).comp ad.measurable).aestronglyMeasurable,
    lin, integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun w => (Local18.heatRead_bound A hr (X t.toNNReal w)).1)
      ((Local18.heatRead_meas A _).comp ad.measurable).aestronglyMeasurable]

theorem readings_of_heat {α : ℝ} {u : Paths.Field Ω} (path : Paths.PathData P F α μ X u)
    (mass : massInput P μ X) (mean : backwardHeat P F X) : ReadingLaw P F X μ := by
  have ad := path.adapted
  have tot (s : ℝ) (hs : 0 ≤ s) : Integrable (endRead X s univ) P := by
    rcases hs.eq_or_lt with h|h
    · subst s
      refine (integrable_const (μ.toMeasure.real univ)).congr ?_
      filter_upwards [path.initial] with w hw
      simp only [endRead,Real.toNNReal_zero,hw]
    exact (mass s h).1
  refine ⟨ad, fun _ _ _ => path.initial.mono fun _ hw => by rw [hw], ?_, ?_, ?_⟩
  · intro t ht A ha
    refine (tot t ht.le).mono' (end_meas ad ha t).aestronglyMeasurable ?_
    filter_upwards with w
    unfold endRead
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact measureReal_mono (subset_univ _)
  · intro s t hs hst A _
    have hr := sub_pos.mpr hst
    refine (tot s hs).mono' ((pair_meas hr A).comp ad.measurable).aestronglyMeasurable ?_
    filter_upwards with w
    unfold heatAt
    rw [← heat_pair _ hr]
    exact (Real.norm_of_nonneg (Local18.heatRead_bound A hr _).1).le.trans
      (Local18.heatRead_bound A hr _).2
  intro s t hs hst A ha E me
  have ht := hs.trans_lt hst
  have hp := sub_pos.mpr hst
  obtain ⟨f,_,reg⟩ := path.fixed t.toNNReal (Real.toNNReal_pos.mpr ht)
  have left : Tendsto
      (fun n => ∫ w in E, Local18.heatRead A (t-s+lag n) (X s.toNNReal w) ∂P)
      atTop (𝓝 (∫ w in E, heatAt X t A s w ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (endRead X s univ)
      (fun n => ((Local18.heatRead_meas _ _).comp ad.measurable).aestronglyMeasurable)
      (tot s hs).integrableOn ?_ ?_
    · intro n
      filter_upwards with w
      have h := Local18.heatRead_bound A (add_pos hp (lag_mem n).1) (X s.toNNReal w)
      exact (Real.norm_of_nonneg h.1).le.trans h.2
    filter_upwards with w
    unfold heatAt
    rw [← heat_pair _ hp]
    exact Local18.positive_heatRead ha hp _
  have right : Tendsto
      (fun n => ∫ w in E, Local18.heatRead A (lag n) (X t.toNNReal w) ∂P)
      atTop (𝓝 (∫ w in E, endRead X t A w ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (endRead X t univ)
      (fun n => ((Local18.heatRead_meas _ _).comp ad.measurable).aestronglyMeasurable)
      (tot t ht.le).integrableOn ?_ ?_
    · intro n
      filter_upwards with w
      have h := Local18.heatRead_bound A (lag_mem n).1 (X t.toNNReal w)
      exact (Real.norm_of_nonneg h.1).le.trans h.2
    filter_upwards [ae_restrict_of_ae reg] with w hw
    exact Local18.terminal_heatRead ha ⟨f w,hw.1,hw.2⟩
  exact tendsto_nhds_unique (left.congr' (Eventually.of_forall fun n =>
    smooth_identity ad mean hs hst (lag_mem n).1 A me)) right

theorem power_readings [F.IsRightContinuous] [F.IsComplete P] {u : Paths.Field Ω}
    {K : Local17.Physical.Law} {α γ : ℝ}
    (sol : Theory15.BoundaryPower P F μ X u K α γ) :
    ReadingLaw P F X μ ∧ ∀ᵐ w ∂P, IsCadlag (fun s => X s w) := by
  rcases sol with ⟨W,h,rfl,rfl⟩ | ⟨δ,N,h,rfl,rfl⟩
  · have a := SHEClosed.Actual.Regularity.gaussian_paths h
    exact ⟨readings_of_heat a (gaussianMassVariation h).1 (gaussianBackwardHeat h), a.cadlag⟩
  · have a := SHEClosed.Actual.Regularity.stable_paths h
    exact ⟨readings_of_heat a (stableMassVariation h).1 (stableBackwardHeat h), a.cadlag⟩

end SHEUnified.Group19
end

#check @SHEUnified.Group19.endRead
#print axioms SHEUnified.Group19.endRead
#check @SHEUnified.Group19.heatAt
#print axioms SHEUnified.Group19.heatAt
#check @SHEUnified.Group19.heat_pair
#print axioms SHEUnified.Group19.heat_pair
#check @SHEUnified.Group19.pair_meas
#print axioms SHEUnified.Group19.pair_meas
#check @SHEUnified.Group19.end_meas
#print axioms SHEUnified.Group19.end_meas
#check @SHEUnified.Group19.ReadingLaw
#print axioms SHEUnified.Group19.ReadingLaw
#check @SHEUnified.Group19.smooth_identity
#print axioms SHEUnified.Group19.smooth_identity
#check @SHEUnified.Group19.readings_of_heat
#print axioms SHEUnified.Group19.readings_of_heat
#check @SHEUnified.Group19.power_readings
#print axioms SHEUnified.Group19.power_readings
#check @Unified.Local18.read_expectation
#print axioms Unified.Local18.read_expectation
#check @Unified.Local18.terminal_heatRead
#print axioms Unified.Local18.terminal_heatRead
#check @Unified.Local18.positive_heatRead
#print axioms Unified.Local18.positive_heatRead
#check @CriticalGeometry.gaussianBackwardHeat
#print axioms CriticalGeometry.gaussianBackwardHeat
#check @CriticalGeometry.stableBackwardHeat
#print axioms CriticalGeometry.stableBackwardHeat
