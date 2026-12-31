import G19MarkScale
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild
open SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open SHEClosed.Actual.Tight SHEClosed.Actual.PathSpace SHEClosed.Actual.Inclusion
open SheTheorem Unified.Stable
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEUnified.Group19.Triangle

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {a : Stable.Index} {r s : Scalar Ω} {P : Measure Ω} [IsProbabilityMeasure P]

theorem scalar_meas (pr : PredictableField F r) :
    Measurable (fun z : (ℝ≥0 × Ω) × ℝ => r z.1.1 z.1.2 z.2) :=
  Measurable.mono pr (MeasurableSpace.prod_mono (gap_pred_le F) le_rfl) le_rfl

theorem scale_meas (pr : PredictableField F r) (w : Ω) :
    Measurable (scaleMark r w) := by
  have q : Measurable (fun z : Point => ((z.1,w),z.2.1)) :=
    (measurable_fst.prodMk measurable_const).prodMk measurable_snd.fst
  exact measurable_fst.prodMk (measurable_snd.fst.prodMk
    (((scalar_meas pr).comp q).mul measurable_snd.snd))

theorem scale_joint_meas (pr : PredictableField F r) :
    Measurable (fun z : Ω × Point => scaleMark r z.1 z.2) := by
  have q : Measurable (fun z : Ω × Point => ((z.2.1,z.1),z.2.2.1)) :=
    (measurable_snd.fst.prodMk measurable_fst).prodMk measurable_snd.snd.fst
  exact measurable_snd.fst.prodMk (measurable_snd.snd.fst.prodMk
    (((scalar_meas pr).comp q).mul measurable_snd.snd.snd))

theorem scale_predictable (pr : PredictableField F r) {g : Ω × Point → ℝ}
    (pg : MarkedPredictable F g) :
    MarkedPredictable F (fun z => g (z.1,scaleMark r z.1 z.2)) := by
  unfold MarkedPredictable at pg ⊢
  letI : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have q : Measurable (fun z : (ℝ≥0 × Ω) × (ℝ × ℝ) =>
      (z.1,z.2.1,r z.1.1 z.1.2 z.2.1 * z.2.2)) :=
    measurable_fst.prodMk (measurable_snd.fst.prodMk
      ((Measurable.comp pr (measurable_fst.prodMk measurable_snd.fst)).mul measurable_snd.snd))
  exact pg.comp q

theorem mix_intensity (un : UnitWeights F a.val r s) (w : Ω)
    {g : Point → ℝ≥0∞} (mg : Measurable g) (gz : ∀ t x, g (t,x,0) = 0) :
    (∫⁻ z, g (scaleMark r w z) ∂intensity a) +
      (∫⁻ z, g (scaleMark s w z) ∂intensity a) = ∫⁻ z, g z ∂intensity a := by
  have mr := mg.comp (scale_meas un.1 w)
  have ms := mg.comp (scale_meas un.2.1 w)
  change (∫⁻ z, (g ∘ scaleMark r w) z ∂intensity a) +
    (∫⁻ z, (g ∘ scaleMark s w) z ∂intensity a) = _
  rw [intensity,lintegral_prod _ mr.aemeasurable,lintegral_prod _ ms.aemeasurable,
    lintegral_prod _ mg.aemeasurable,← lintegral_add_left mr.lintegral_prod_right']
  apply lintegral_congr
  intro t
  have ur : Measurable (fun y => (g ∘ scaleMark r w) (t,y)) := mr.comp (measurable_prodMk_left (x:=t))
  have us : Measurable (fun y => (g ∘ scaleMark s w) (t,y)) := ms.comp (measurable_prodMk_left (x:=t))
  have ug : Measurable (fun y => g (t,y)) := mg.comp (measurable_prodMk_left (x:=t))
  rw [lintegral_prod _ ur.aemeasurable,lintegral_prod _ us.aemeasurable,
    lintegral_prod _ ug.aemeasurable,← lintegral_add_left ur.lintegral_prod_right']
  apply lintegral_congr
  intro x
  obtain ⟨hr,hs,h⟩ := un.2.2 t w x
  exact mix_marks hr hs h (ug.comp (measurable_prodMk_left (x:=x))) (gz t x)

end SHEUnified.Group19.Triangle
end

#check @SHEUnified.Group19.Triangle.scalar_meas
#print axioms SHEUnified.Group19.Triangle.scalar_meas
#check @SHEUnified.Group19.Triangle.scale_meas
#print axioms SHEUnified.Group19.Triangle.scale_meas
#check @SHEUnified.Group19.Triangle.scale_joint_meas
#print axioms SHEUnified.Group19.Triangle.scale_joint_meas
#check @SHEUnified.Group19.Triangle.scale_predictable
#print axioms SHEUnified.Group19.Triangle.scale_predictable
#check @SHEUnified.Group19.Triangle.mix_intensity
#print axioms SHEUnified.Group19.Triangle.mix_intensity

