import L14Increment.HeatEvent
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Stable
open scoped Topology NNReal ENNReal
namespace SHEUnified.L14Increment
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Stable.Index}
open SHEClosed.Actual SHEClosed.Actual.Driven
variable {k : ℕ} {γ α s M : ℝ} {T : ℝ≥0}
  {μ ν : FiniteMeasure ℝ}

open Unified.Mild
open scoped BoundedContinuousFunction
variable {N : ℕ} {t : ℝ≥0} {r : ℝ} {g : Test} {x u : Paths.Field Ω} {p : Control F}


theorem value_meas_field (hx : Paths.PredictableField F.predictable x)
    {E : Type*} [MeasurableSpace E] {t : E → ℝ≥0} {w : E → Ω} {y : E → ℝ}
    (mt : Measurable t) (mw : Measurable w) (my : Measurable y) :
    Measurable (fun z => x (t z) (w z) (y z)) := by
  have h : Measurable (fun z : (ℝ≥0 × Ω) × ℝ => x z.1.1 z.1.2 z.2) :=
    Measurable.mono hx (MeasurableSpace.prod_mono (predictable_le_ambient F) le_rfl) le_rfl
  exact h.comp ((mt.prodMk mw).prodMk my)

theorem head_meas (μ : FiniteMeasure ℝ) (k : ℕ)
    (hx : Paths.PredictableField F.predictable x) (f : Resolve.Probe) (r : ℝ) (t : ℝ≥0) :
    Measurable (head μ k x f r t) := by
  unfold head
  by_cases h : t = 0
  · simp only [h,ite_true]
    exact measurable_const
  have m : Measurable (fun z : Ω × ℝ => (x t z.1 z.2:ℝ) * (f.flow (r-t)).f z.2) :=
    (NNReal.continuous_coe.measurable.comp
      (value_meas_field hx measurable_const measurable_fst measurable_snd)).mul
      ((f.flow _).f.continuous.measurable.comp measurable_snd)
  simp only [ite_eq_right h]
  exact (m.stronglyMeasurable.integral_prod_right' (ν:=volume)).measurable

theorem trial_meas (J : Band a k α) (γ : ℝ) (μ ν : FiniteMeasure ℝ)
    (hx : Paths.PredictableField F.predictable x) (hu : Paths.PredictableField F.predictable u)
    (f : Resolve.Probe) (r : ℝ) (t : ℝ≥0) :
    Measurable (trial J γ μ ν x u f r t) := by
  have m (v : Paths.Field Ω) (hv : Paths.PredictableField F.predictable v) :
      Measurable (fun z : (Ω × ℝ≥0) × ℝ => J.size γ (back f r t) v z.1.1 z.1.2 z.2) :=
    ((back_good f r t).1.comp (measurable_fst.snd.prodMk measurable_snd)).mul
      (Limit.clip_meas _ _ _ measurable_snd
        (value_meas_field hv measurable_fst.snd measurable_fst.fst measurable_snd))
  have p := ((J.gap_meas (m x hx) (m u hu)).stronglyMeasurable.integral_prod_right'
    (ν:=volume)).integral_prod_right'
    (ν:=((volume : Measure ℝ).comap NNReal.toReal).restrict (Ioc 0 t))
  exact Real.measurable_exp.comp (((head_meas ν k hx f r t).sub
    (head_meas μ k hu f r t)).neg.sub p.measurable)

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.head_meas
#print axioms SHEUnified.L14Increment.trial_meas
