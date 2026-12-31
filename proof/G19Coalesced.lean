import G19MarkIntensity
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild
open SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open SHEClosed.Actual.Tight SHEClosed.Actual.PathSpace SHEClosed.Actual.Inclusion
open SheTheorem Unified.Stable
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEUnified.Group19.Triangle

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {a : Stable.Index} {r s : Scalar Ω} {P : Measure Ω} [IsProbabilityMeasure P]

def live : Set Point := {q | q.2.2 ≠ 0}

theorem live_meas : MeasurableSet live :=
  measurable_snd.snd (measurableSet_singleton (0:ℝ)).compl

theorem live_full (a : Stable.Index) : ∀ᵐ q ∂intensity a, q ∈ live := by
  have h : intensity a (univ ×ˢ univ ×ˢ Iic (0:ℝ)) = 0 := by
    rw [intensity_rectangle,marks_nonpositive,mul_zero,mul_zero]
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp h] with q hq
  exact fun he => hq ⟨mem_univ _,mem_univ _,le_of_eq he⟩

def coalesced (r s : Scalar Ω) (w : Ω) (M N : Measure Point) : Measure Point :=
  (M.map (scaleMark r w) + N.map (scaleMark s w)).restrict live

theorem lintegral_coalesced (pr : PredictableField F r) (ps : PredictableField F s) (w : Ω)
    (M N : Measure Point) {g : Point → ℝ≥0∞} (mg : Measurable g)
    (g0 : ∀ t x, g (t,x,0) = 0) :
    (∫⁻ q, g q ∂coalesced r s w M N) =
      (∫⁻ q, g (scaleMark r w q) ∂M) + ∫⁻ q, g (scaleMark s w q) ∂N := by
  have e : live.indicator g = g := by
    funext q
    by_cases h : q ∈ live
    · exact indicator_of_mem h _
    have hz : q.2.2 = 0 := not_ne_iff.mp h
    rw [indicator_of_notMem h,← g0 q.1 q.2.1,← hz]
  rw [coalesced,← lintegral_indicator live_meas,e,lintegral_add_measure,
    lintegral_map mg (scale_meas pr w),lintegral_map mg (scale_meas ps w)]

theorem coalesced_intensity (un : UnitWeights F a.val r s) (w : Ω) :
    coalesced r s w (intensity a) (intensity a) = intensity a := by
  ext1 A hA
  let g := (A ∩ live).indicator (fun _ : Point => (1:ℝ≥0∞))
  have hg : Measurable g := measurable_const.indicator (hA.inter live_meas)
  have h0 (t x) : g (t,x,0) = 0 :=
    indicator_of_notMem (show (t,x,(0:ℝ)) ∉ A ∩ live from fun h => h.2 rfl) _
  have he := (lintegral_coalesced un.1 un.2.1 w (intensity a) (intensity a) hg h0).trans
    (mix_intensity un w hg h0)
  have h : A ∩ live =ᵐ[intensity a] A := by
    filter_upwards [live_full a] with q hq
    simp [hq]
  unfold g at he
  rw [lintegral_indicator (hA.inter live_meas),setLIntegral_one,
    lintegral_indicator (hA.inter live_meas),setLIntegral_one,measure_congr h,
    coalesced,Measure.restrict_apply (hA.inter live_meas),inter_assoc,inter_self] at he
  rw [coalesced,Measure.restrict_apply hA,he]

theorem integral_coalesced (pr : PredictableField F r) (ps : PredictableField F s) (w : Ω)
    (M N : Measure Point) {g : Point → ℝ} (mg : Measurable g)
    (g0 : ∀ t x, g (t,x,0) = 0) (gi : Integrable g (coalesced r s w M N)) :
    (∫ q, g q ∂coalesced r s w M N) =
      (∫ q, g (scaleMark r w q) ∂M) + ∫ q, g (scaleMark s w q) ∂N := by
  have e : live.indicator g = g := by
    funext q
    by_cases h : q ∈ live
    · exact indicator_of_mem h _
    have hz : q.2.2 = 0 := not_ne_iff.mp h
    rw [indicator_of_notMem h,← g0 q.1 q.2.1,← hz]
  have hg : Integrable (live.indicator g) (M.map (scaleMark r w) + N.map (scaleMark s w)) :=
    (integrable_indicator_iff live_meas).mpr gi
  rw [e] at hg
  rw [coalesced,← integral_indicator live_meas,e,integral_add_measure hg.left_of_add_measure
    hg.right_of_add_measure,integral_map (scale_meas pr w).aemeasurable mg.aestronglyMeasurable,
    integral_map (scale_meas ps w).aemeasurable mg.aestronglyMeasurable]

theorem cut_coalesced (pr : PredictableField F r) (ps : PredictableField F s) (w : Ω)
    (M N : Measure Point) {g : Point → ℝ} (mg : Measurable g)
    (g0 : ∀ t x, g (t,x,0) = 0) (gi : Integrable g (coalesced r s w M N))
    (t : ℝ≥0) :
    (∫ q in {q : Point | q.1 ≤ t}, g q ∂coalesced r s w M N) =
      (∫ q in {q : Point | q.1 ≤ t}, g (scaleMark r w q) ∂M) +
      ∫ q in {q : Point | q.1 ≤ t}, g (scaleMark s w q) ∂N := by
  let A := {q : Point | q.1 ≤ t}
  have ma : MeasurableSet A := measurableSet_le measurable_fst measurable_const
  have hz (u x) : A.indicator g (u,x,0) = 0 := by
    by_cases h : (u,x,(0:ℝ)) ∈ A <;> simp [h,g0]
  rw [← integral_indicator ma,← integral_indicator ma,← integral_indicator ma,
    integral_coalesced pr ps w M N (mg.indicator ma) hz (gi.indicator ma)]
  rfl

end SHEUnified.Group19.Triangle
end

#check @SHEUnified.Group19.Triangle.live
#print axioms SHEUnified.Group19.Triangle.live
#check @SHEUnified.Group19.Triangle.live_meas
#print axioms SHEUnified.Group19.Triangle.live_meas
#check @SHEUnified.Group19.Triangle.live_full
#print axioms SHEUnified.Group19.Triangle.live_full
#check @SHEUnified.Group19.Triangle.coalesced
#print axioms SHEUnified.Group19.Triangle.coalesced
#check @SHEUnified.Group19.Triangle.lintegral_coalesced
#print axioms SHEUnified.Group19.Triangle.lintegral_coalesced
#check @SHEUnified.Group19.Triangle.coalesced_intensity
#print axioms SHEUnified.Group19.Triangle.coalesced_intensity
#check @SHEUnified.Group19.Triangle.integral_coalesced
#print axioms SHEUnified.Group19.Triangle.integral_coalesced
#check @SHEUnified.Group19.Triangle.cut_coalesced
#print axioms SHEUnified.Group19.Triangle.cut_coalesced

