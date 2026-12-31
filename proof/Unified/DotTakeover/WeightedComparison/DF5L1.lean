import Unified.DotTakeover.WeightedComparison.DF5Joint
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-! Two complementary L1 estimates.  A fixed centre uses dilated Lebesgue
    measure and a restriction.  Integrating in the centre uses translation
    invariance and the L1 contraction of conditional expectation. -/
open MeasureTheory Set Filter Unified SheTheorem ProbabilityTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace CriticalGeometry.DF5

set_option maxHeartbeats 1200000

attribute [local instance] slabTimeProb slabSpaceProb
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {μ : FiniteMeasure ℝ} {X Y : Paths.Process Ω}
    {u v : Paths.Field Ω} {α γ k h s ρ : ℝ}


theorem slice_estimate {f : ℝ → ℝ} (hi : Integrable f) (hh : 0 < h) (x : ℝ) :
    ‖∫ y, f (x+Real.sqrt h*y) ∂slabSpace‖ ≤
      |(Real.sqrt h)⁻¹| * ∫ z, ‖f z‖ := by
  let g (z : ℝ) := f (x+z)
  have ig : Integrable g :=
    (measurePreserving_add_left volume x).integrable_comp_of_integrable hi
  have im := (integrable_comp_mul_left_iff g (Real.sqrt_pos.mpr hh).ne').mpr ig
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (setIntegral_le_integral im.norm (ae_of_all _ fun _ => norm_nonneg _)).trans_eq ?_
  rw [Measure.integral_comp_mul_left (fun z => ‖g z‖) (Real.sqrt h),smul_eq_mul]
  exact congrArg (fun a : ℝ => |(Real.sqrt h)⁻¹| * a)
    (integral_add_left_eq_self (μ := volume) (f := fun z => ‖f z‖) x)

/-- Genuine L1 integrability holds for each legal section, even before
    conditioning.  No positive-part estimate or spectral input is needed. -/
theorem raw_integrable (px : Paths.PathData P F α μ X u)
    (py : Paths.PathData P F α μ Y v) (mx : massInput P μ X) (my : massInput P μ Y)
    (hh : 0 < h) (hs : 0 < s) (k x : ℝ) :
    Integrable (rawError X Y u v s h k x) P := by
  obtain ⟨L,mL,eL⟩ := errorVersion px py hs h
  let A := slabGap X Y s h + slabHeat X Y s h
  let d := |(Real.sqrt h)⁻¹|
  have iA : Integrable A (P.prod slabTime) := (gapOnSlab px py mx my hs hh).add
    (slabHeatIntegrable px py hs hh (gapAtTime px py mx my hs).1)
  let B (w : Ω) (r : ℝ) := ∫ y, L w r (x+Real.sqrt h*y) ∂slabSpace
  have mB : Measurable (Function.uncurry B) := by
    have mt : Measurable (fun p : (Ω × ℝ) × ℝ => (p.1,x + Real.sqrt h * p.2)) := by fun_prop
    exact ((mL.comp mt).stronglyMeasurable.integral_prod_right' (ν := slabSpace)).measurable
  have est : ∀ᵐ w ∂P, ∀ᵐ r ∂slabTime, ‖B w r‖ ≤ d * A (w,r) := by
    filter_upwards [eL,errorDisintegration px py hs hh] with w ew dw
    filter_upwards [dw] with r hr
    unfold B
    rw [ew]
    exact (slice_estimate hr.1 hh x).trans
      (mul_le_mul_of_nonneg_left hr.2.2 (abs_nonneg _))
  have iB : Integrable (fun w => ∫ r, B w r ∂slabTime) P := by
    refine (iA.integral_prod_left.const_mul d).mono'
      (mB.stronglyMeasurable.integral_prod_right (ν := slabTime)).aestronglyMeasurable ?_
    filter_upwards [est,iA.prod_right_ae] with w hw iw
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_const_mul]
    exact integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (iw.const_mul d) hw
  rw [rawEqualsBox X Y u v hh s k x]
  refine (iB.const_mul (h^(-k)/weight x)).congr ?_
  filter_upwards [eL] with w ew
  simp only [boxAverage,B,ew,integral_const_mul]

theorem shifted_positive (L : Ω → ℝ → ℝ → ℝ) (hh : 0 < h) (k : ℝ) (t : ℝ≥0)
    (sh : Integrable (Function.uncurry (shiftedBox h L))
      (volume.prod (P.prod (slabTime.prod slabSpace))))
    (E : ℝ → Ω → ℝ) (me : Measurable (Function.uncurry E))
    (ce : ∀ᵐ x, E x =ᵐ[P] P[boxAverage h k L x | F t]) :
    Integrable (fun x => weight x * ∫ w, max (E x w) 0 ∂P) := by
  let B (x : ℝ) (w : Ω) := ∫ z, shiftedBox h L x (w,z) ∂slabTime.prod slabSpace
  have ib : Integrable (Function.uncurry B) (volume.prod P) :=
    ((measurePreserving_prodAssoc volume P (slabTime.prod slabSpace)).integrable_comp_of_integrable
      sh).integral_prod_left
  have m : Measurable (fun x => weight x * ∫ w, max (E x w) 0 ∂P) :=
    weightTest.continuous.measurable.mul
      ((me.max (measurable_const (a := 0))).stronglyMeasurable.integral_prod_right'
        (ν := P)).measurable
  refine (ib.norm.integral_prod_left.const_mul (h^(-k))).mono' m.aestronglyMeasurable ?_
  filter_upwards [ce,sh.prod_right_ae] with x ex hx
  have wx : 0 < weight x := Real.exp_pos _
  have ie : Integrable (E x) P := integrable_condExp.congr ex.symm
  have bound : (∫ w, max (E x w) 0 ∂P) ≤ ∫ w, ‖boxAverage h k L x w‖ ∂P := by
    have le : (∫ w, max (E x w) 0 ∂P) ≤ ∫ w, ‖E x w‖ ∂P := by
      refine integral_mono ie.pos_part ie.norm (fun w => ?_)
      rw [Real.norm_eq_abs]
      exact max_le (le_abs_self _) (abs_nonneg _)
    refine le.trans ?_
    rw [integral_congr_ae (ex.mono fun _ e => congrArg (fun t : ℝ => ‖t‖) e)]
    exact integral_norm_condExp_le (m := F t) (μ := P) (boxAverage h k L x)
  rw [Real.norm_of_nonneg (mul_nonneg wx.le (integral_nonneg fun w => le_max_right (E x w) 0))]
  refine (mul_le_mul_of_nonneg_left bound wx.le).trans_eq ?_
  rw [← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hx.prod_right_ae] with w hw
  have eq : weight x * boxAverage h k L x w = h^(-k) * B x w := by
    unfold B
    erw [integral_prod _ hw,boxAverage]
    simp only [Function.uncurry_apply_pair,shiftedBox,integral_const_mul]
    field_simp
  simpa only [Function.uncurry_apply_pair,norm_mul,Real.norm_of_nonneg wx.le,
    Real.norm_of_nonneg (Real.rpow_nonneg hh.le (-k))] using congrArg (fun t : ℝ => ‖t‖) eq

end CriticalGeometry.DF5

#check @CriticalGeometry.DF5.slice_estimate
#print axioms CriticalGeometry.DF5.slice_estimate
#check @CriticalGeometry.DF5.raw_integrable
#print axioms CriticalGeometry.DF5.raw_integrable
#check @CriticalGeometry.DF5.shifted_positive
#print axioms CriticalGeometry.DF5.shifted_positive
