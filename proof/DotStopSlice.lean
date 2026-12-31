import DotStopEnergy

open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open Unified Unified.Local16 Unified.Laplace30 Unified.Laplace30.Coarse
open scoped NNReal ENNReal Topology
noncomputable section
namespace DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
universe u
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
local instance : BorelSpace Unified.Laplace30.State := Unified.Theory15.stateBorel

variable {α γ K e R δ : ℝ} {T : ℝ≥0} {r : Regularization α}
    {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {D : ClockRoot.Driver P F α} {X : Paths.Process Ω} {a : Paths.Field Ω}
    {μ : Unified.Laplace30.State}

/-- Product-a.e. evaluation of the weak density at the reflected physical
time. The exceptional deterministic endpoint is removed before reflection. -/
theorem actual_slice (sol : SchemePath D r.scheme γ μ X a) (T : ℝ≥0) (δ : ℝ) :
    ∀ᵐ p ∂(((volume : Measure ℝ).restrict (Ioc δ ((T:ℝ)+δ))).prod P),
    (X ((T:ℝ)+δ-p.1).toNNReal p.2).toMeasure =
      Paths.densityMeasure (a ((T:ℝ)+δ-p.1).toNNReal p.2) := by
  have h := scheme_data sol
  have hj := SHEClosed.Conditional.jump_null P X
    (fun t => (h.adapted t).mono (F.le _) le_rfl) h.cadlag
  have hp : ∀ᵐ p ∂P.prod (volume.restrict (Ioi (0:ℝ))),
      (X p.2.toNNReal p.1 : Measure ℝ) = Paths.densityMeasure (a p.2.toNNReal p.1) := by
    filter_upwards [h.leftDensity,hj] with p he hd
    exact (congrArg FiniteMeasure.toMeasure hd.symm).trans he
  have ht : ∀ᵐ p ∂((volume.restrict (Ioi (0:ℝ))).prod P),
      (X p.1.toNNReal p.2 : Measure ℝ) = Paths.densityMeasure (a p.1.toNNReal p.2) :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae hp
  let b := (T:ℝ)+δ
  have hm := ((volume : Measure ℝ).measurePreserving_sub_left b).restrict_preimage
    (measurableSet_Ioi (a:=(0:ℝ)))
  have he : (fun s : ℝ => b-s) ⁻¹' Ioi (0:ℝ) = Iio b := by
    ext
    simp
  rw [he] at hm
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hsub : Ioo δ ((T:ℝ)+δ) ⊆ Iio b := Ioo_subset_Iio_self
  exact ((hm.prod (MeasurePreserving.id P)).quasiMeasurePreserving.ae ht).filter_mono
    (ae_mono (Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl))

def atDensity (a : Paths.Field Ω) (T : ℝ≥0) (δ : ℝ) (p : ℝ × Ω) (x : ℝ) :=
  (a ((T:ℝ)+δ-p.1).toNNReal p.2 x : ℝ)

theorem density_meas (h : Paths.PredictableField F.predictable a) (T : ℝ≥0) (δ : ℝ) :
    Measurable (Function.uncurry (atDensity a T δ)) := by
  have ha := Measurable.mono h (MeasurableSpace.prod_mono
    (SheTheorem.predictable_le_ambient F) le_rfl) le_rfl
  have hf : Measurable (fun p : (ℝ × Ω) × ℝ =>
      ((((T:ℝ)+δ-p.1.1).toNNReal,p.1.2),p.2)) := by fun_prop
  exact NNReal.continuous_coe.measurable.comp (ha.comp hf)

theorem density_value (h : Paths.PredictableField F.predictable a) (t : ℝ≥0) (ω : Ω)
    (hx : (X t ω).toMeasure = Paths.densityMeasure (a t ω)) (f : ℝ → ℝ) :
    Unified.Laplace30.payoff f (X t ω) =
      Real.exp (-(∫ y, (a t ω y : ℝ) * f y)) := by
  have hu : Measurable (a t ω) := by
    let _ : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    have hh : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => a p.1.1 p.1.2 p.2) := h
    exact hh.comp ((measurable_const (a := (t,ω))).prodMk measurable_id)
  rw [Unified.Laplace30.payoff,obs,hx,Paths.densityMeasure,integral_withDensity_eq_integral_smul hu]
  simp only [NNReal.smul_def,smul_eq_mul]

end DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
end
