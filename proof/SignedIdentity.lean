import SameDriver
import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec

open MeasureTheory Set Filter Unified SheTheorem
open scoped Topology NNReal ENNReal BoundedContinuousFunction
namespace CriticalGeometry

noncomputable def variationState (ν ξ : FiniteMeasure ℝ) : FiniteMeasure ℝ :=
  ⟨((ν : Measure ℝ).toSignedMeasure - (ξ : Measure ℝ).toSignedMeasure).totalVariation,
    inferInstance⟩

theorem densitySigned {ν : FiniteMeasure ℝ} {f : ℝ → ℝ≥0} (mf : Measurable f)
    (d : (ν : Measure ℝ) = Paths.densityMeasure f) :
    Integrable (fun x => (f x : ℝ)) ∧
    (ν : Measure ℝ).toSignedMeasure = volume.withDensityᵥ (fun x => (f x : ℝ)) := by
  have m : Measurable fun x => (f x : ℝ≥0∞) := by fun_prop
  have fin : (∫⁻ x, (f x : ℝ≥0∞)) ≠ ∞ := by
    have bound := measure_ne_top (ν : Measure ℝ) univ
    rw [show (ν : Measure ℝ) =
      volume.withDensity (fun x => (f x : ℝ≥0∞)) from d,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at bound
    exact bound
  refine ⟨?_,?_⟩
  · simpa using integrable_toReal_of_lintegral_ne_top m.aemeasurable fin
  · have e := withDensityᵥ_toReal m.aemeasurable fin
    simp only [ENNReal.coe_toReal] at e
    rw [e]
    congr 1

theorem gapDensity {ν ξ : FiniteMeasure ℝ} {f g : ℝ → ℝ≥0} (mf : Measurable f)
    (mg : Measurable g) (d : (ν : Measure ℝ) = Paths.densityMeasure f)
    (e : (ξ : Measure ℝ) = Paths.densityMeasure g) :
    Integrable (fun x => weight x * |(f x : ℝ) - g x|) ∧
    (∫ x, weight x * |(f x : ℝ) - g x|) = gap ν ξ := by
  obtain ⟨i,p⟩ := densitySigned mf d
  obtain ⟨j,q⟩ := densitySigned mg e
  constructor
  · exact (i.sub j).abs.bdd_mul weightTest.continuous.aestronglyMeasurable
      (ae_of_all _ fun x => weightTest.norm_coe_le_norm x)
  · rw [gap,SignedMeasure.totalVariation_eq_variation,p,q,← withDensityᵥ_sub i j,
      Measure.variation_withDensityᵥ (i.sub j)]
    rw [integral_withDensity_eq_integral_toReal_smul
      (by dsimp; fun_prop) (ae_of_all _ fun _ => eNorm_lt_top)]
    simp [Real.eNorm_eq_ofReal_abs,smul_eq_mul,mul_comm]

theorem heatGapDensity (ν ξ : FiniteMeasure ℝ) {t : ℝ} (ht : 0 < t) :
    Integrable (fun x => weight x * HeatStart.evolve (variationState ν ξ) t x) ∧
    (∫ x, weight x * HeatStart.evolve (variationState ν ξ) t x) = heatGap t ν ξ := by
  let σ := variationState ν ξ
  constructor
  · exact (HeatStart.integrable σ ht).bdd_mul weightTest.continuous.aestronglyMeasurable
      (ae_of_all _ fun x => weightTest.norm_coe_le_norm x)
  · change (∫ x, weightTest x * HeatStart.evolve σ t x) = _
    simp_rw [mul_comm (weightTest _)]
    rw [HeatStart.tested_scaling σ weightTest ht,
      integral_prod _ (HeatStart.scaledTest_integrable σ weightTest t)]
    rfl


noncomputable def zoomLaw (ν : Measure ℝ) (h k x : ℝ) :=
  ENNReal.ofReal (h ^ (-k-1/2)) • ν.map (fun z => (z-x)/Real.sqrt h)

noncomputable def zoomSigned (ν ξ : FiniteMeasure ℝ) (h k x : ℝ) : SignedMeasure ℝ :=
  h ^ (-k-1/2) • ((ν : Measure ℝ).toSignedMeasure -
    (ξ : Measure ℝ).toSignedMeasure).map (fun z => (z-x)/Real.sqrt h)

theorem zoomVariation (ν ξ : FiniteMeasure ℝ) {h : ℝ} (hh : 0 < h) (k x : ℝ) :
    (zoomSigned ν ξ h k x).totalVariation = zoomLaw (variationState ν ξ) h k x := by
  have inj : MeasurableEmbedding (fun z : ℝ => (z-x)/Real.sqrt h) := by
    have p := (Real.sqrt_pos.mpr hh).ne'
    let e : ℝ ≃ᵐ ℝ :=
      { toFun := fun z => (z-x)/Real.sqrt h
        invFun := fun y => x + Real.sqrt h * y
        left_inv := by intro z; field_simp; ring
        right_inv := by intro y; field_simp; ring
        measurable_toFun := by change Measurable fun z : ℝ => (z-x)/Real.sqrt h; fun_prop
        measurable_invFun := by change Measurable fun y : ℝ => x + Real.sqrt h * y; fun_prop }
    exact e.measurableEmbedding
  rw [SignedMeasure.totalVariation_eq_variation,zoomSigned,VectorMeasure.variation_smul,
    inj.variation_map,zoomLaw,variationState]
  simp only [SignedMeasure.totalVariation_eq_variation]
  have he : (↑‖h ^ (-k-1/2)‖₊ : ℝ≥0∞) = ENNReal.ofReal (h ^ (-k-1/2)) := by
    change ‖h ^ (-k-1/2)‖ₑ = _
    rw [← ofReal_norm,Real.norm_of_nonneg (by positivity)]
  rw [← he]
  rfl

theorem zoomChain (ν : Measure ℝ) {H h : ℝ} (hH : 0 < H) (hh : 0 < h) (k x : ℝ) :
    zoomLaw (zoomLaw ν H k x) (h/H) k 0 = zoomLaw ν h k x := by
  unfold zoomLaw
  rw [Measure.map_smul (hf := by fun_prop),Measure.map_map (by fun_prop) (by fun_prop),smul_smul,
    ← ENNReal.ofReal_mul (by positivity),← Real.mul_rpow (by positivity) hH.le,
    div_mul_cancel₀ _ hH.ne']
  congr 2
  funext z
  simp only [Function.comp_apply,sub_zero,Real.sqrt_div hh.le]
  field_simp

theorem heatZoomKernel {h r : ℝ} (hh : 0 < h) (hr : 0 < r) (x y z : ℝ) :
    heatKernel r (y - (z-x)/Real.sqrt h) =
      Real.sqrt h * heatKernel (h*r) (x+Real.sqrt h*y-z) := by
  have t := heatScale (mul_pos hh hr) (x+Real.sqrt h*y-z)
  rw [Real.sqrt_mul hh.le,mul_assoc,show (x+Real.sqrt h*y-z)/(Real.sqrt h*Real.sqrt r) =
    (y - (z-x)/Real.sqrt h)/Real.sqrt r by field_simp; ring,heatScale hr] at t
  exact mul_left_cancel₀ (Real.sqrt_pos.mpr hr).ne' (by rw [t]; ring)

theorem heatZoom (ν : FiniteMeasure ℝ) {h r : ℝ} (hh : 0 < h) (hr : 0 < r) (k x y : ℝ) :
    (∫ z, heatKernel r (y-z) ∂zoomLaw ν h k x) =
      h^(-k) * HeatStart.evolve ν (h*r) (x+Real.sqrt h*y) := by
  rw [zoomLaw,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul,
    integral_map (by fun_prop)
      (show Continuous (fun z => heatKernel r (y-z)) from (continuous_heatKernel hr).comp (continuous_const.sub continuous_id)).aestronglyMeasurable]
  simp_rw [heatZoomKernel hh hr,integral_const_mul]
  rw [← mul_assoc,Real.sqrt_eq_rpow,← Real.rpow_add hh,sub_add_cancel]
  rfl


noncomputable def slabTime := (volume : Measure ℝ).restrict (Icc 0 1)
noncomputable def slabSpace := (volume : Measure ℝ).restrict (Icc (-1/2) (1/2))

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {μ : FiniteMeasure ℝ} {X Y : Paths.Process Ω}
    {u v : Paths.Field Ω} {α s h k : ℝ}

noncomputable def shiftedBox (h : ℝ) (L : Ω → ℝ → ℝ → ℝ)
    (x : ℝ) (z : Ω × ℝ × ℝ) :=
  L z.1 z.2.1 (x + Real.sqrt h * z.2.2)

theorem shiftAverage (L : Ω → ℝ → ℝ → ℝ)
    (hi : Integrable (Function.uncurry (shiftedBox h L))
      (volume.prod (P.prod (slabTime.prod slabSpace)))) :
    (∫ x, ∫ z, shiftedBox h L x z ∂P.prod (slabTime.prod slabSpace)) =
      ∫ w, ∫ r, ∫ x, L w r x ∂volume ∂slabTime ∂P := by
  unfold slabTime slabSpace at *
  erw [integral_integral_swap hi,integral_prod _ hi.integral_prod_right]
  apply integral_congr_ae
  filter_upwards [hi.integral_prod_right.prod_right_ae] with w hw
  erw [integral_prod _ hw]
  apply integral_congr_ae
  filter_upwards with r
  change (∫ y in Icc (-1/2:ℝ) (1/2), ∫ x, L w r (x+Real.sqrt h*y)) = _
  simp_rw [integral_add_right_eq_self]
  norm_num [setIntegral_const,Measure.real,Real.volume_Icc]

noncomputable def boxAverage (h k : ℝ) (L : Ω → ℝ → ℝ → ℝ) (x : ℝ) (w : Ω) :=
  ∫ r, ∫ y, (h^(-k) / weight x) * L w r (x+Real.sqrt h*y) ∂slabSpace ∂slabTime

theorem conditionedBox (hh : 0 < h) (k : ℝ) (t : ℝ≥0) (L : Ω → ℝ → ℝ → ℝ)
    (hi : Integrable (Function.uncurry (shiftedBox h L))
      (volume.prod (P.prod (slabTime.prod slabSpace))))
    (E : ℝ → Ω → ℝ) (e : ∀ᵐ x, E x =ᵐ[P] P[boxAverage h k L x | F t]) :
    Integrable (fun x => weight x * ∫ w, E x w ∂P) ∧
    (∀ᵐ x, Integrable (E x) P) ∧
    (∫ w, ∫ r, ∫ x, L w r x ∂volume ∂slabTime ∂P) =
      h^k * ∫ x, weight x * ∫ w, E x w ∂P := by
  have avg := shiftAverage L hi
  unfold slabTime slabSpace at *
  have congr : (fun x => weight x * ∫ w, E x w ∂P) =ᵐ[volume]
      fun x => h^(-k) * ∫ z, shiftedBox h L x z ∂P.prod (slabTime.prod slabSpace) := by
    filter_upwards [e,hi.prod_right_ae] with x ex hx
    erw [integral_congr_ae ex,integral_condExp (F.le t),integral_prod _ hx,
      ← integral_const_mul,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hx.prod_right_ae] with w hw
    have wx : weight x ≠ 0 := (Real.exp_pos _).ne'
    erw [integral_prod _ hw,boxAverage]
    simp only [Function.uncurry_apply_pair,shiftedBox,integral_const_mul,slabSpace,slabTime]
    field_simp
  refine ⟨(hi.integral_prod_left.const_mul _).congr congr.symm,
    e.mono (fun _ ex => integrable_condExp.congr ex.symm),?_⟩
  rw [integral_congr_ae congr,integral_const_mul,← mul_assoc,← Real.rpow_add hh,
    add_neg_cancel,Real.rpow_zero,one_mul,← avg]
  rfl


noncomputable def densityError (X Y : Paths.Process Ω) (u v : Paths.Field Ω)
    (s h : ℝ) (w : Ω) (r z : ℝ) :=
  weight z * (|(u (s+h*r).toNNReal w z : ℝ) - v (s+h*r).toNNReal w z| -
    HeatStart.evolve (variationState (X s.toNNReal w) (Y s.toNNReal w)) (h*r) z)

/-- The integrand before conditioning, with the exact spatial ratio and the
total variation of the normalized signed initial measure. -/
noncomputable def rawError (X Y : Paths.Process Ω) (u v : Paths.Field Ω)
    (s h k x : ℝ) (w : Ω) :=
  let ζ := zoomSigned (X s.toNNReal w) (Y s.toNNReal w) h k x
  ∫ r, ∫ y, weight (x+Real.sqrt h*y) / weight x *
    (|height h k u (s+h*r).toNNReal w (x+Real.sqrt h*y) -
      height h k v (s+h*r).toNNReal w (x+Real.sqrt h*y)| -
      ∫ z, heatKernel r (y-z) ∂ζ.totalVariation) ∂slabSpace ∂slabTime

theorem slabPositive : ∀ᵐ r ∂slabTime, 0 < r := by
  rw [slabTime,← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  exact (ae_restrict_mem measurableSet_Ioc).mono fun _ hr => hr.1

omit m in
theorem rawEqualsBox (X Y : Paths.Process Ω) (u v : Paths.Field Ω)
    (hh : 0 < h) (s k x : ℝ) :
    rawError X Y u v s h k x = boxAverage h k (densityError X Y u v s h) x := by
  funext w
  apply integral_congr_ae
  filter_upwards [slabPositive] with r hr
  apply integral_congr_ae
  filter_upwards with y
  simp only [height,densityError,zoomVariation _ _ hh,heatZoom _ hh hr,← mul_sub,
    abs_mul,abs_of_pos (Real.rpow_pos_of_pos hh (-k))]
  ring

omit [IsProbabilityMeasure P] in
theorem currentOnSlab (px : Paths.PathData P F α μ X u) (hs : 0 < s) (hh : 0 < h) :
    ∀ᵐ w ∂P, ∀ᵐ r ∂slabTime,
      (X (s+h*r).toNNReal w : Measure ℝ) = Paths.densityMeasure (u (s+h*r).toNNReal w) := by
  have q : QuasiMeasurePreserving (fun r : ℝ => s+h*r) volume volume :=
    (measurePreserving_add_left volume s).quasiMeasurePreserving.comp
      (Measure.quasiMeasurePreserving_smul volume hh.ne')
  filter_upwards [Mild.current_density px (s+h).toNNReal] with w hw
  have ae := q.ae ((ae_restrict_iff' measurableSet_Ioc).mp hw)
  unfold slabTime
  filter_upwards [ae_restrict_of_ae ae,ae_restrict_mem measurableSet_Icc] with r ar hr
  apply ar
  rw [Real.coe_toNNReal _ (by positivity)]
  exact ⟨add_pos_of_pos_of_nonneg hs (mul_nonneg hh.le hr.1),
    add_le_add_right (mul_le_of_le_one_right hh.le hr.2) _⟩

omit [IsProbabilityMeasure P] in
theorem fieldSlice (pu : Paths.PredictableField F.predictable u) (t : ℝ≥0) (w : Ω) :
    Measurable (u t w) := by
  let _ : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have p : Measurable (fun z : (ℝ≥0 × Ω) × ℝ => u z.1.1 z.1.2 z.2) := pu
  exact p.comp ((measurable_const (a := (t,w))).prodMk measurable_id)

theorem spatialSlice {ν ξ : FiniteMeasure ℝ} {f g : ℝ → ℝ≥0} (mf : Measurable f)
    (mg : Measurable g) (d : (ν : Measure ℝ) = Paths.densityMeasure f)
    (e : (ξ : Measure ℝ) = Paths.densityMeasure g) (a b : FiniteMeasure ℝ)
    {t : ℝ} (ht : 0 < t) :
    let l := fun z => weight z * (|(f z : ℝ)-g z| - HeatStart.evolve (variationState a b) t z)
    Integrable l ∧ (∫ z, l z) = gap ν ξ - heatGap t a b ∧
      (∫ z, ‖l z‖) ≤ gap ν ξ + heatGap t a b := by
  obtain ⟨i,p⟩ := gapDensity mf mg d e
  obtain ⟨j,q⟩ := heatGapDensity a b ht
  simp only [mul_sub,← p,← q]
  refine ⟨i.sub j,integral_sub i j,?_⟩
  rw [← integral_add i j]
  apply integral_mono (i.sub j).norm (i.add j)
  intro z
  have x := mul_nonneg (show 0 ≤ weight z from (Real.exp_pos _).le) (abs_nonneg ((f z : ℝ) - g z))
  have y := mul_nonneg (show 0 ≤ weight z from (Real.exp_pos _).le)
    (HeatStart.nonneg (variationState a b) t z)
  simp only [Pi.add_apply,Pi.sub_apply,Real.norm_eq_abs,abs_le]
  constructor <;> linarith

omit [IsProbabilityMeasure P] in
theorem errorDisintegration (px : Paths.PathData P F α μ X u)
    (py : Paths.PathData P F α μ Y v) (hs : 0 < s) (hh : 0 < h) :
    ∀ᵐ w ∂P, ∀ᵐ r ∂slabTime,
      Integrable (densityError X Y u v s h w r) ∧
      (∫ z, densityError X Y u v s h w r z) =
        gap (X (s+h*r).toNNReal w) (Y (s+h*r).toNNReal w) -
        heatGap (h*r) (X s.toNNReal w) (Y s.toNNReal w) ∧
      (∫ z, ‖densityError X Y u v s h w r z‖) ≤
        gap (X (s+h*r).toNNReal w) (Y (s+h*r).toNNReal w) +
        heatGap (h*r) (X s.toNNReal w) (Y s.toNNReal w) := by
  filter_upwards [currentOnSlab px hs hh,currentOnSlab py hs hh] with w hx hy
  filter_upwards [hx,hy,slabPositive] with r e d hr
  exact spatialSlice (fieldSlice px.predictable (s+h*r).toNNReal w)
    (fieldSlice py.predictable (s+h*r).toNNReal w) e d (X s.toNNReal w) (Y s.toNNReal w)
    (mul_pos hh hr)


theorem slabTimeProb : IsProbabilityMeasure slabTime :=
  ⟨by norm_num [slabTime,Measure.restrict_apply,Real.volume_Icc]⟩

theorem slabSpaceProb : IsProbabilityMeasure slabSpace :=
  ⟨by norm_num [slabSpace,Measure.restrict_apply,Real.volume_Icc]⟩

attribute [local instance] slabTimeProb slabSpaceProb

set_option maxHeartbeats 600000 in
theorem shiftedIntegrable (L : Ω → ℝ → ℝ → ℝ)
    (mL : Measurable (fun p : (Ω × ℝ) × ℝ => L p.1.1 p.1.2 p.2))
    (A : Ω × ℝ → ℝ) (iA : Integrable A (P.prod slabTime))
    (le : ∀ᵐ w ∂P, ∀ᵐ r ∂slabTime, Integrable (L w r) ∧
      (∫ z, ‖L w r z‖) ≤ A (w,r)) (h : ℝ) :
    Integrable (Function.uncurry (shiftedBox h L))
      (volume.prod (P.prod (slabTime.prod slabSpace))) := by
  let B (q : Ω × ℝ) := ∫ z, ‖L q.1 q.2 z‖
  have mB : StronglyMeasurable B := mL.stronglyMeasurable.norm.integral_prod_right'
  have ok : ∀ᵐ z ∂P.prod slabTime, Integrable (L z.1 z.2) ∧ B z ≤ A z := by
    have m1 : MeasurableSet {q : Ω × ℝ | Integrable (L q.1 q.2)} :=
      measurableSet_integrable (f := fun q : Ω × ℝ => L q.1 q.2) mL.stronglyMeasurable
    obtain ⟨a,ma,ea⟩ := iA.aestronglyMeasurable
    have e : ∀ᵐ z ∂P.prod slabTime, Integrable (L z.1 z.2) ∧ B z ≤ a z := by
      apply (Measure.ae_prod_iff_ae_ae (m1.inter (measurableSet_le mB.measurable ma.measurable))).mpr
      filter_upwards [le,Measure.ae_ae_of_ae_prod ea] with w hw ew
      filter_upwards [hw,ew] with r hr er
      exact ⟨hr.1,hr.2.trans_eq er⟩
    filter_upwards [e,ea] with z hz he
    exact ⟨hz.1,hz.2.trans_eq he.symm⟩
  have proj : MeasurePreserving (fun p : Ω × ℝ × ℝ => (p.1,p.2.1))
      (P.prod (slabTime.prod slabSpace)) (P.prod slabTime) :=
    measurePreserving_fst.comp ((measurePreserving_prodAssoc P slabTime slabSpace).symm _)
  have meas : Measurable (Function.uncurry (shiftedBox h L)) := by
    exact mL.comp ((measurable_snd.fst.prodMk measurable_snd.snd.fst).prodMk
      (measurable_fst.add ((measurable_const (a := Real.sqrt h)).mul measurable_snd.snd.snd)))
  apply (integrable_prod_iff' meas.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [proj.quasiMeasurePreserving.ae ok] with z hz
    change Integrable (L z.1 z.2.1 ∘ fun x => x + Real.sqrt h*z.2.2) volume
    exact (measurePreserving_add_right volume
      (Real.sqrt h*z.2.2)).integrable_comp_of_integrable (g := L z.1 z.2.1) hz.1
  · have iB : Integrable B (P.prod slabTime) := by
      refine iA.mono' mB.aestronglyMeasurable ?_
      filter_upwards [ok] with q hq
      rw [Real.norm_of_nonneg (show 0 ≤ B q from integral_nonneg fun _ => norm_nonneg _)]
      exact hq.2
    refine (proj.integrable_comp_of_integrable iB).congr ?_
    filter_upwards with z
    exact (integral_add_right_eq_self (fun x => ‖L z.1 z.2.1 x‖) (Real.sqrt h*z.2.2)).symm


theorem variationDensity {ν ξ : FiniteMeasure ℝ} {f g : ℝ → ℝ≥0} (mf : Measurable f)
    (mg : Measurable g) (d : (ν : Measure ℝ) = Paths.densityMeasure f)
    (e : (ξ : Measure ℝ) = Paths.densityMeasure g) (φ : ℝ → ℝ) :
    (∫ y, φ y ∂(variationState ν ξ : Measure ℝ)) =
      ∫ y, |(f y : ℝ) - g y| * φ y := by
  obtain ⟨i,p⟩ := densitySigned mf d
  obtain ⟨j,q⟩ := densitySigned mg e
  change (∫ y, φ y ∂((ν : Measure ℝ).toSignedMeasure -
    (ξ : Measure ℝ).toSignedMeasure).totalVariation) = _
  rw [SignedMeasure.totalVariation_eq_variation,p,q,← withDensityᵥ_sub i j,
    Measure.variation_withDensityᵥ (i.sub j),integral_withDensity_eq_integral_toReal_smul
    (by dsimp; fun_prop) (ae_of_all _ fun _ => eNorm_lt_top)]
  simp [Real.eNorm_eq_ofReal_abs,smul_eq_mul]

omit [IsProbabilityMeasure P] in
theorem ambientField (pu : Paths.PredictableField F.predictable u) :
    Measurable (fun z : (ℝ≥0 × Ω) × ℝ => (u z.1.1 z.1.2 z.2 : ℝ)) := by
  have p : Measurable (fun z : (ℝ≥0 × Ω) × ℝ => u z.1.1 z.1.2 z.2) :=
    Measurable.mono pu (MeasurableSpace.prod_mono (predictable_le_ambient F) le_rfl) le_rfl
  exact NNReal.continuous_coe.measurable.comp p

omit [IsProbabilityMeasure P] in
/-- At a fixed deterministic s, choose a jointly measurable version of the heat
convolution, simultaneously at all lags and positions outside one null set. -/
theorem variationVersion (px : Paths.PathData P F α μ X u)
    (py : Paths.PathData P F α μ Y v) (hs : 0 < s) :
    ∃ A : Ω → ℝ → ℝ → ℝ, Measurable (fun p : (Ω × ℝ) × ℝ => A p.1.1 p.1.2 p.2) ∧
      ∀ᵐ w ∂P, ∀ t z, A w t z =
        HeatStart.evolve (variationState (X s.toNNReal w) (Y s.toNNReal w)) t z := by
  obtain ⟨a,ma,ca,ea⟩ := SHEClosed.Joint.continuous_slice px s hs
  obtain ⟨b,mb,cb,eb⟩ := SHEClosed.Joint.continuous_slice py s hs
  let A (w : Ω) (t z : ℝ) := ∫ y, |(a w y : ℝ) - b w y| * heatKernel t (z-y)
  refine ⟨A,?_,?_⟩
  · have mat : Measurable (fun p : ((Ω × ℝ) × ℝ) × ℝ => (a p.1.1.1 p.2 : ℝ)) :=
      (NNReal.continuous_coe.measurable.comp ma).comp (measurable_fst.fst.fst.prodMk measurable_snd)
    have mbt : Measurable (fun p : ((Ω × ℝ) × ℝ) × ℝ => (b p.1.1.1 p.2 : ℝ)) :=
      (NNReal.continuous_coe.measurable.comp mb).comp (measurable_fst.fst.fst.prodMk measurable_snd)
    have mk : Measurable (fun p : ((Ω × ℝ) × ℝ) × ℝ => heatKernel p.1.1.2 (p.1.2-p.2)) := by
      unfold heatKernel
      apply Measurable.ite (measurableSet_lt measurable_const measurable_fst.fst.snd)
      · fun_prop
      · exact measurable_const
    exact ((continuous_abs.measurable.comp (mat.sub mbt)).mul mk).stronglyMeasurable.integral_prod_right'.measurable
  · filter_upwards [ea,eb] with w e d t z
    exact (variationDensity (ca w).measurable (cb w).measurable e d
      (fun y => heatKernel t (z-y))).symm

omit [IsProbabilityMeasure P] in
theorem errorVersion (px : Paths.PathData P F α μ X u)
    (py : Paths.PathData P F α μ Y v) (hs : 0 < s) (h : ℝ) :
    ∃ L : Ω → ℝ → ℝ → ℝ, Measurable (fun p : (Ω × ℝ) × ℝ => L p.1.1 p.1.2 p.2) ∧
      ∀ᵐ w ∂P, L w = densityError X Y u v s h w := by
  obtain ⟨A,mA,eA⟩ := variationVersion px py hs
  let L (w : Ω) (r z : ℝ) := weight z *
    (|(u (s+h*r).toNNReal w z : ℝ) - v (s+h*r).toNNReal w z| - A w (h*r) z)
  refine ⟨L,?_,?_⟩
  · have m1 : Measurable (fun p : (Ω × ℝ) × ℝ =>
        (((s+h*p.1.2).toNNReal,p.1.1),p.2)) := by fun_prop
    have m2 : Measurable (fun p : (Ω × ℝ) × ℝ => ((p.1.1,h*p.1.2),p.2)) := by fun_prop
    exact (weightTest.continuous.measurable.comp measurable_snd).mul
      ((continuous_abs.measurable.comp (((ambientField px.predictable).comp m1).sub
        ((ambientField py.predictable).comp m1))).sub (mA.comp m2))
  · filter_upwards [eA] with w e
    funext r z
    simp only [L,densityError,e]


noncomputable def slabGap (X Y : Paths.Process Ω) (s h : ℝ) (q : Ω × ℝ) :=
  gap (X (s+h*q.2).toNNReal q.1) (Y (s+h*q.2).toNNReal q.1)

noncomputable def slabHeat (X Y : Paths.Process Ω) (s h : ℝ) (q : Ω × ℝ) :=
  heatGap (h*q.2) (X s.toNNReal q.1) (Y s.toNNReal q.1)

omit [IsProbabilityMeasure P] in
theorem slabHeatIntegrable (px : Paths.PathData P F α μ X u)
    (py : Paths.PathData P F α μ Y v) (hs : 0 < s) (hh : 0 < h)
    (ig : Integrable (fun w => gap (X s.toNNReal w) (Y s.toNNReal w)) P) :
    Integrable (slabHeat X Y s h) (P.prod slabTime) := by
  obtain ⟨A,mA,eA⟩ := variationVersion px py hs
  have ver : Measurable (fun p : (Ω × ℝ) × ℝ => weight p.2 * A p.1.1 (h*p.1.2) p.2) := by
    have m2 : Measurable (fun p : (Ω × ℝ) × ℝ => ((p.1.1,h*p.1.2),p.2)) := by fun_prop
    exact (weightTest.continuous.measurable.comp measurable_snd).mul (mA.comp m2)
  have ef := (Measure.quasiMeasurePreserving_fst (ν := slabTime)).ae eA
  have sf := (Measure.quasiMeasurePreserving_snd (μ := P)).ae slabPositive
  have mf : AEStronglyMeasurable (slabHeat X Y s h) (P.prod slabTime) := by
    refine (ver.stronglyMeasurable.integral_prod_right' (ν := volume)).aestronglyMeasurable.congr ?_
    filter_upwards [ef,sf] with q eq hr
    simp only [eq]
    exact (heatGapDensity _ _ (mul_pos hh hr)).2
  have i := (measurePreserving_fst (ν := slabTime)).integrable_comp_of_integrable ig
  apply (i.const_mul (Real.exp (h/2))).mono' mf
  have top : ∀ᵐ r ∂slabTime, r ≤ 1 := (ae_restrict_mem measurableSet_Icc).mono fun _ hr => hr.2
  filter_upwards [sf,(Measure.quasiMeasurePreserving_snd (μ := P)).ae top] with q p r
  obtain ⟨nn,le⟩ := heatGapBound (mul_pos hh p).le (X s.toNNReal q.1) (Y s.toNNReal q.1)
  exact (Real.norm_of_nonneg nn).trans_le
    (le.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (mul_le_of_le_one_right hh.le r) (by norm_num))) (gap_nonneg _ _)))


/-- Weighted-comparison identity. The only integrability inputs concern the
unconditional gap. No assumption is made on a signed integral or its sign. -/
theorem signedIdentity (px : Paths.PathData P F α μ X u) (py : Paths.PathData P F α μ Y v)
    (hh : 0 < h) (hs : 400*h < s) (k : ℝ)
    (ig : Integrable (fun w => gap (X s.toNNReal w) (Y s.toNNReal w)) P)
    (iG : Integrable (slabGap X Y s h) (P.prod slabTime))
    (E : ℝ → Ω → ℝ)
    (ce : ∀ᵐ x, E x =ᵐ[P] P[rawError X Y u v s h k x | F (s-400*h).toNNReal]) :
    let G := meanGap P (realPath X) (realPath Y)
    let H := fun r => ∫ w, heatGap (h*r) (X s.toNNReal w) (Y s.toNNReal w) ∂P
    let J := fun x => weight x * ∫ w, E x w ∂P
    Integrable (fun r => G (s+h*r)) slabTime ∧ Integrable H slabTime ∧
      Integrable J ∧ (∀ᵐ x, Integrable (E x) P) ∧
      (∫ r, G (s+h*r) - H r ∂slabTime) = h^k * ∫ x, J x := by
  have hs' : 0 < s := by linarith
  obtain ⟨L,mL,eL⟩ := errorVersion px py hs' h
  have iH := slabHeatIntegrable px py hs' hh ig
  have e := errorDisintegration px py hs' hh
  have sh : Integrable (Function.uncurry (shiftedBox h L))
      (volume.prod (P.prod (slabTime.prod slabSpace))) := by
    refine shiftedIntegrable L mL _ (iG.add iH) ?_ h
    filter_upwards [eL,e] with w hw dw
    rw [hw]
    exact dw.mono fun _ hr => ⟨hr.1,hr.2.2⟩
  have c : ∀ᵐ x, E x =ᵐ[P] P[boxAverage h k L x | F (s-400*h).toNNReal] := by
    filter_upwards [ce] with x hx
    apply hx.trans
    apply condExp_congr_ae
    rw [rawEqualsBox X Y u v hh s k x]
    filter_upwards [eL] with w hw
    simp only [boxAverage,hw]
  obtain ⟨ij,ie,id⟩ := conditionedBox hh k _ L sh E c
  refine ⟨iG.integral_prod_right,iH.integral_prod_right,ij,ie,?_⟩
  calc
    _ = ∫ r, ∫ w, (slabGap X Y s h - slabHeat X Y s h) (w,r) ∂P ∂slabTime := by
        apply integral_congr_ae
        filter_upwards [iG.prod_left_ae,iH.prod_left_ae] with r gr hr
        exact (integral_sub gr hr).symm
    _ = ∫ w, ∫ r, (slabGap X Y s h - slabHeat X Y s h) (w,r) ∂slabTime ∂P :=
      (integral_integral_swap (f := fun w r =>
        (slabGap X Y s h - slabHeat X Y s h) (w,r)) (iG.sub iH)).symm
    _ = _ := by
      refine Eq.trans ?_ id
      apply integral_congr_ae
      filter_upwards [eL,e] with w hw dw
      rw [hw]
      exact integral_congr_ae (dw.mono fun _ hr => hr.2.1.symm)

end CriticalGeometry
