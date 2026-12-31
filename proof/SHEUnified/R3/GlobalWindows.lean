import SHEUnified.R3.GlobalSource
import SHEUnified.R3.MarkedRestriction

open MeasureTheory Set ProbabilityTheory Unified.Theory13 Unified.Theory14
open scoped NNReal ENNReal
noncomputable section
namespace SHEUnified.R3

variable {D : Finset ℤ} {Ω : Type} [m : MeasurableSpace Ω]
    {P : Measure Ω} {F : Filtration ℝ≥0 m} {L : Dual.Model D}
    {N : ℤ → Ω → Measure Dual.Raw}

/-- An observation of a truncated driver at time s uses no information
after s, even when the truncation time is greater than s. -/
theorem window_adapted
    (ha : ∀ (i : ↥D) s, Measurable[F s] (fun ω => (N i.val ω).restrict (Source.past s)))
    (T : ℝ≥0) (i : ↥D) (s : ℝ≥0) :
    Measurable[F s] (fun ω => (window T N i.val ω).restrict (Source.past s)) := by
  have hm : Measurable (fun μ : Measure Dual.Raw => μ.restrict (Source.past T)) := by
    apply Measure.measurable_of_measurable_coe
    intro A hA
    simp_rw [Measure.restrict_apply hA]
    exact Measure.measurable_coe (hA.inter (Source.past_meas T))
  simp_rw [window,Measure.restrict_comm (Source.past_meas s)]
  exact hm.comp (ha i s)

theorem window_marked (h : MarkedCompensation D (endless L) P F N) (T : ℝ≥0) :
    MarkedCompensation D (Dual.fullIntensity L T) P F (window T N) := by
  rw [← endless_past]
  exact restrict_marked h (Source.past_meas T)

/-- One filtration and one Poisson record for all finite times. -/
structure CommonDriver (L : Dual.Model D) (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (N : ℤ → Ω → Measure Dual.Raw) : Prop where
  adapted : ∀ (i : ↥D) t, Measurable[F t] (fun ω => (N i.val ω).restrict (Source.past t))
  axis : ∀ T : ℝ≥0, Dual.AxisPRM P L T (window T N)
  marked : MarkedCompensation D (endless L) P F N

theorem driver_windows (C : CommonDriver L P F N) (T : ℝ≥0) :
    let M := window T N
    Dual.SitePRM P L T (Dual.positive M) ∧
    (∀ (i : ↥D) t, Measurable[F t] (fun ω => (M i.val ω).restrict (Source.past t))) ∧
    PositiveCompensation L T P F M ∧
    (∀ i ∈ D, HasCompensator P F (clock T) (L.κ.restrict (Ici L.ε)) (M i)) ∧
    ∀ s ≤ T, window s M = window s N := by
  have hc := window_marked C.marked T
  exact ⟨(C.axis T).toSite,window_adapted C.adapted T,marked_positive hc,marked_full hc,
    fun _ hs => window_window hs N⟩

theorem raw_common_driver (L : Dual.Model D) :
    CommonDriver L (Source.law D (endless L)) (Source.history D) (Source.noise D) := by
  have hy : MeasurePreserving id (Source.law D (endless L)) (Source.law D (endless L)) :=
    MeasurePreserving.id _
  exact ⟨Source.adapted,window_axis hy,recorded_marked D (endless L) (endless_zero L)⟩

theorem usual_common_driver [IsProbabilityMeasure P] [P.IsComplete] {Y : Ω → Source.Space D}
    (hy : MeasurePreserving Y P (Source.law D (endless L))) :
    CommonDriver L P (Source.Lift.usual P (Source.Lift.recorded hy.measurable))
      (Source.Lift.driver Y) :=
  ⟨Source.Lift.usual_adapted hy,window_axis hy,usual_marked hy (endless_zero L)⟩

/-- The canonical source has independent future, complete right-continuous
filtration and no extra assumptions on the marked driving measures. -/
theorem canonical_common_driver (L : Dual.Model D) :
    let δ := endless L
    let P := Source.Lift.prob D δ
    let Y := Source.Lift.projection D δ
    let F := Source.Lift.usual P
      (Source.Lift.recorded (Source.Lift.projection_preserving D δ).measurable)
    P.IsComplete ∧ F.IsComplete P ∧ F.IsRightContinuous ∧
      (∀ t, Indep (F t) (Source.Lift.later Y t) P) ∧
      CommonDriver L P F (Source.Lift.driver Y) := by
  have hy := Source.Lift.projection_preserving D (endless L)
  exact ⟨inferInstance,inferInstance,inferInstance,Source.Lift.right_future hy,usual_common_driver hy⟩

end SHEUnified.R3
