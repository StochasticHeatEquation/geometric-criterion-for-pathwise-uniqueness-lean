import G19ScaledIntegral
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild
open SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open SHEClosed.Actual.Tight SHEClosed.Actual.PathSpace SHEClosed.Actual.Inclusion
open SheTheorem Unified.Stable
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEUnified.Group19.Triangle

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {a : Stable.Index} {r s : Scalar Ω} {P : Measure Ω} [IsProbabilityMeasure P]

open Unified.Shift
variable {D B : MarkedPRM a P F} {E : Set (Ω × Point)}

def inverseLive (r : Scalar Ω) (E : Set (Ω × Point)) : Set (Ω × Point) :=
  {z | (z.1,scaleMark r z.1 z.2) ∈ E ∧ scaleMark r z.1 z.2 ∈ live}

theorem inverse_predictable (pr : PredictableField F r) (h : predSet F E) :
    predSet F (inverseLive r E) := by
  letI : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have q : Measurable (fun z : (ℝ≥0 × Ω) × (ℝ × ℝ) =>
      (z.1,z.2.1,r z.1.1 z.1.2 z.2.1 * z.2.2)) :=
    measurable_fst.prodMk (measurable_snd.fst.prodMk
      ((Measurable.comp pr (measurable_fst.prodMk measurable_snd.fst)).mul measurable_snd.snd))
  exact (q h).inter (q.snd.snd (measurableSet_singleton (0:ℝ)).compl)

theorem window_pred {C : Set Point} (hC : MeasurableSet C) :
    predSet F (univ ×ˢ C) := by
  letI : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have ht : Measurable (fun z : ℝ≥0 × Ω => z.1) := Picard.predictable_time
  exact MeasurableSet.univ.inter (((ht.comp measurable_fst).prodMk measurable_snd) hC)

theorem section_scaled (pr : PredictableField F r) (ps : PredictableField F s)
    (w : Ω) (M N : Measure Point) (h : predSet F E) :
    coalesced r s w M N (Prod.mk w ⁻¹' E) =
      M (Prod.mk w ⁻¹' inverseLive r E) + N (Prod.mk w ⁻¹' inverseLive s E) := by
  have hs : MeasurableSet (Prod.mk w ⁻¹' E) := measurable_prodMk_left h.meas
  rw [coalesced,Measure.restrict_apply hs,Measure.add_apply,
    Measure.map_apply (scale_meas pr w) (hs.inter live_meas),
    Measure.map_apply (scale_meas ps w) (hs.inter live_meas)]
  rfl

theorem compensated_count (D B : MarkedPRM a P F)
    (un : UnitWeights F a.val r s) (h : predSet F E) :
    AEMeasurable (fun w => scaledSum D B r s w (Prod.mk w ⁻¹' E)) P ∧
    (∫⁻ w, scaledSum D B r s w (Prod.mk w ⁻¹' E) ∂P) = (P.prod (intensity a)) E := by
  have hr := inverse_predictable un.1 h
  have hs := inverse_predictable un.2.1 h
  obtain ⟨mr,er⟩ := count_lift D hr
  obtain ⟨ms,es⟩ := count_lift B hs
  simp_rw [scaledSum,section_scaled un.1 un.2.1 _ _ _ h]
  refine ⟨mr.add ms,?_⟩
  rw [lintegral_add_left' mr,er,es,Measure.prod_apply hr.meas,Measure.prod_apply hs.meas,
    Measure.prod_apply h.meas,← lintegral_add_left (measurable_measure_prodMk_left hr.meas)]
  apply lintegral_congr
  intro w
  exact (section_scaled un.1 un.2.1 w _ _ h).symm.trans
    (congrArg (fun M : Measure Point => M (Prod.mk w ⁻¹' E)) (coalesced_intensity un w))

theorem scaled_meas [F.IsComplete P] (D B : MarkedPRM a P F)
    (un : UnitWeights F a.val r s) {C : Set Point} (hC : MeasurableSet C) :
    Measurable (fun w => scaledSum D B r s w C) := by
  have ha := (compensated_count D B un (window_pred hC)).1
  have he (w : Ω) : Prod.mk w ⁻¹' (univ ×ˢ C) = C := by ext; simp
  simp_rw [he] at ha
  letI : P.IsComplete := ⟨fun _ hs => F.le 0 _ (Filtration.IsComplete.measurableSet_of_null hs 0)⟩
  intro U hU
  exact (ha.nullMeasurable hU).measurable_of_complete

theorem scaled_mean (D B : MarkedPRM a P F) (un : UnitWeights F a.val r s)
    {C : Set Point} (hC : MeasurableSet C) :
    (∫⁻ w, scaledSum D B r s w C ∂P) = intensity a C := by
  have h := (compensated_count D B un (window_pred hC)).2
  have he (w : Ω) : Prod.mk w ⁻¹' (univ ×ˢ C) = C := by ext; simp
  simpa only [he,Measure.prod_prod,measure_univ,one_mul] using h

end SHEUnified.Group19.Triangle
end

#check @SHEUnified.Group19.Triangle.inverseLive
#print axioms SHEUnified.Group19.Triangle.inverseLive
#check @SHEUnified.Group19.Triangle.inverse_predictable
#print axioms SHEUnified.Group19.Triangle.inverse_predictable
#check @SHEUnified.Group19.Triangle.window_pred
#print axioms SHEUnified.Group19.Triangle.window_pred
#check @SHEUnified.Group19.Triangle.section_scaled
#print axioms SHEUnified.Group19.Triangle.section_scaled
#check @SHEUnified.Group19.Triangle.compensated_count
#print axioms SHEUnified.Group19.Triangle.compensated_count
#check @SHEUnified.Group19.Triangle.scaled_meas
#print axioms SHEUnified.Group19.Triangle.scaled_meas
#check @SHEUnified.Group19.Triangle.scaled_mean
#print axioms SHEUnified.Group19.Triangle.scaled_mean

