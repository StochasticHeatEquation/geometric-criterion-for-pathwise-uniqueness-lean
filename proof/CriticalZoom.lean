import SignedIdentity

open MeasureTheory Set Filter Unified SheTheorem TopologicalSpace
open scoped Topology NNReal ENNReal BoundedContinuousFunction
namespace CriticalGeometry

open SHEClosed.Conditional
variable {Ω : Type*} [m : MeasurableSpace Ω]

/-- Recover joint evaluation in the actual sigma algebra of finite measures. -/
theorem measurePathJoint (X : Paths.Process Ω) (mX : ∀ t, Measurable (X t))
    (cX : ∀ w, IsCadlag fun t => X t w) :
    Measurable (fun p : Ω × ℝ => X p.2.toNNReal p.1) := by
  let Y (p : Ω × ℝ) := (X p.2.toNNReal p.1 : Measure ℝ)
  have closed (S : Set ℝ) (hS : IsClosed S) : Measurable fun p => Y p S := by
    let δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
    have hp (n : ℕ) : 0 < δ n := by unfold δ; positivity
    have ht : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    let g (n : ℕ) := thickenedIndicator (hp n) S
    let f (n : ℕ) : ℝ →ᵇ ℝ :=
      ⟨⟨fun x => (g n x).toReal, NNReal.continuous_coe.comp (g n).continuous⟩,
        (g n).map_bounded'⟩
    have a (n : ℕ) : Measurable fun p => ∫ x, f n x ∂Y p :=
      right_joint (g := fun t w => ∫ x, f n x ∂(X t w : Measure ℝ))
        (fun t => (pairing_measurable (f n)).comp (mX t))
        (fun w => (cX w).isRightContinuous.continuous_comp (FiniteMeasure.continuous_integral (f n)))
    have b : Measurable fun p => (Y p S).toReal :=
      measurable_of_tendsto_metrizable a (tendsto_pi_nhds.mpr fun p =>
        tendsto_integral_thickenedIndicator_of_isClosed (μ := (X p.2.toNNReal p.1 : Measure ℝ))
          (F := S) hS hp ht)
    have E : (fun p => ENNReal.ofReal ((Y p S).toReal)) = fun p => Y p S := funext fun p =>
      ENNReal.ofReal_toReal (measure_ne_top (X p.2.toNNReal p.1 : Measure ℝ) S)
    rw [← E]
    exact b.ennreal_ofReal
  have my : Measurable Y := by
    apply Measure.measurable_of_measurable_coe
    refine MeasurableSpace.induction_on_inter
      (C := fun S _ => Measurable fun p => Y p S)
      (BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed) isPiSystem_isClosed
      (closed ∅ isClosed_empty) closed ?_ ?_
    · intro S hS ih
      have fin (p) : Y p S ≠ ∞ := measure_ne_top (X p.2.toNNReal p.1 : Measure ℝ) _
      simp_rw [measure_compl hS (fin _)]
      exact (closed univ isClosed_univ).sub ih
    · intro V hd hv ih
      simp_rw [measure_iUnion hd hv]
      exact Measurable.tsum ih
  exact my.subtype_mk

noncomputable def zoomState (ν : FiniteMeasure ℝ) (h k x : ℝ) : FiniteMeasure ℝ :=
  ⟨zoomLaw ν h k x,by
    refine ⟨?_⟩
    rw [zoomLaw,smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩

theorem zoomJoint (h k : ℝ) :
    Measurable (fun p : FiniteMeasure ℝ × ℝ => zoomState p.1 h k p.2) := by
  let G (p : ℝ × ℝ) := (p.1-p.2)/Real.sqrt h
  have mg : Measurable G := by unfold G; fun_prop
  let d (x : ℝ) : FiniteMeasure ℝ := ⟨Measure.dirac x,inferInstance⟩
  have md : Measurable d := Measure.measurable_dirac.subtype_mk
  have joint := FiniteMeasure.measurable_fun_prod.comp
    ((measurable_fst (α := FiniteMeasure ℝ) (β := ℝ)).prodMk (md.comp measurable_snd))
  have e (p : FiniteMeasure ℝ × ℝ) :
      zoomLaw p.1 h k p.2 = ENNReal.ofReal (h ^ (-k-1/2)) •
        ((p.1 : Measure ℝ).prod (d p.2)).map G := by
    simp only [d,FiniteMeasure.toMeasure_mk,Measure.prod_dirac]
    rw [Measure.map_map mg (by fun_prop)]
    rfl
  have mZ : Measurable (fun p : FiniteMeasure ℝ × ℝ => zoomLaw p.1 h k p.2) := by
    apply Measure.measurable_of_measurable_coe
    intro S hS
    simp_rw [e,smul_apply,smul_eq_mul]
    exact measurable_const.mul ((Measure.measurable_coe hS).comp ((Measure.measurable_map G mg).comp joint))
  exact mZ.subtype_mk


variable {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    {μ : FiniteMeasure ℝ} {α γ ρ k s h l : ℝ}
    {X Y : Paths.Process Ω} {u v : Paths.Field Ω} {Φ : FiniteMeasure ℝ → ℝ}

noncomputable def atZoom (Φ : FiniteMeasure ℝ → ℝ) (X : Paths.Process Ω)
    (k h l x : ℝ) (w : Ω) :=
  Φ (zoomState (X (l-h).toNNReal w) h k x)

noncomputable def zoomAffinity (P : Measure Ω) (Φ : FiniteMeasure ℝ → ℝ)
    (X Y : Paths.Process Ω) (k ρ h l x : ℝ) :=
  affinity P h ρ (atZoom Φ X k h l x) (atZoom Φ Y k h l x)

omit [IsProbabilityMeasure P] in
theorem zoomVersion (path : Paths.PathData P F α μ X u)
    (mΦ : Measurable Φ) (k h : ℝ) :
    ∃ Z : (ℝ × ℝ) × Ω → ℝ, Measurable Z ∧
      ∀ᵐ w ∂P, ∀ l x, Z ((l,x),w) = atZoom Φ X k h l x w := by
  obtain ⟨Y,mY,cY,eY⟩ := cadlag_version P X (fun t => path.adapted.measurable) path.cadlag
  have m0 : Measurable (fun p : (ℝ × ℝ) × Ω => (p.2,p.1.1-h)) := by fun_prop
  refine ⟨_,mΦ.comp ((zoomJoint h k).comp (((measurePathJoint Y mY cY).comp m0).prodMk
    measurable_fst.snd)),?_⟩
  filter_upwards [eY] with w ew l x
  simp only [Function.comp_apply,atZoom,ew]

theorem zoomAffinityMeasurable (px : Paths.PathData P F α μ X u)
    (py : Paths.PathData P F α μ Y v) (mΦ : Measurable Φ) (k ρ h : ℝ) :
    Measurable (fun p : ℝ × ℝ => zoomAffinity P Φ X Y k ρ h p.1 p.2) := by
  obtain ⟨Z,mZ,eZ⟩ := zoomVersion px mΦ k h
  obtain ⟨W,mW,eW⟩ := zoomVersion py mΦ k h
  have m := (Real.continuous_sqrt.measurable.comp (mZ.mul mW)).stronglyMeasurable.integral_prod_right' (ν := P)
  have eq : (fun p : ℝ × ℝ => zoomAffinity P Φ X Y k ρ h p.1 p.2) =
      fun p => h^(-ρ) * ∫ w, Real.sqrt (Z (p,w) * W (p,w)) ∂P := by
    funext p
    unfold zoomAffinity affinity
    apply congrArg (fun z => h^(-ρ) * z)
    apply integral_congr_ae
    filter_upwards [eZ,eW] with w ez ew
    rw [← ez,← ew]
  rw [eq]
  exact measurable_const.mul m.measurable

theorem gapMassBound (ν ξ : FiniteMeasure ℝ) :
    gap ν ξ ≤ (ν : Measure ℝ).real univ + (ξ : Measure ℝ).real univ := by
  let A := (ν : Measure ℝ).toSignedMeasure
  let B := (ξ : Measure ℝ).toSignedMeasure
  have le : (A-B).totalVariation ≤ (ν : Measure ℝ) + (ξ : Measure ℝ) := by
    rw [SignedMeasure.totalVariation_eq_variation]
    exact VectorMeasure.variation_sub_le.trans (by simp [A,B,Measure.variation_toSignedMeasure])
  have iw : Integrable weight (A-B).totalVariation := weightTest.integrable _
  have b := integral_mono iw (integrable_const (1:ℝ))
    (fun x => Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.sqrt_nonneg _)))
  rw [integral_const,smul_eq_mul,mul_one] at b
  refine b.trans ?_
  rw [← measureReal_add_apply]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (le univ)

omit [IsProbabilityMeasure P] in
/-- Changing time in one coordinate preserves product-null sets.
No measurability of the exceptional predicate is required. -/
theorem timeProductAE {Q R : Measure ℝ} [SFinite Q] [SFinite R] {f : ℝ → ℝ}
    (mf : Measurable f) (q : QuasiMeasurePreserving f Q R)
    {p : Ω × ℝ → Prop} (e : ∀ᵐ z ∂P.prod R, p z) :
    ∀ᵐ z ∂P.prod Q, p (z.1,f z.2) := by
  obtain ⟨N,hN,mN,nN⟩ := exists_measurable_superset_of_null (ae_iff.mp e)
  have a : ∀ᵐ z ∂P.prod R, z ∉ N := by simpa only [ae_iff,not_not,ofPred_mem_eq] using nN
  have b : ∀ᵐ z ∂P.prod Q, (z.1,f z.2) ∉ N := by
    apply (Measure.ae_prod_iff_ae_ae (mN.compl.preimage
      (measurable_fst.prodMk (mf.comp measurable_snd)))).mpr
    filter_upwards [Measure.ae_ae_of_ae_prod a] with w hw
    exact q.ae hw
  exact b.mono fun z hz => by_contra fun hn => hz (hN hn)

omit [IsProbabilityMeasure P] in
theorem jointCurrent [SFinite P] (path : Paths.PathData P F α μ X u) :
    ∀ᵐ z ∂P.prod (volume.restrict (Ioi (0:ℝ))),
      (X z.2.toNNReal z.1 : Measure ℝ) = Paths.densityMeasure (u z.2.toNNReal z.1) := by
  have j := jump_null P X (fun t => path.adapted.measurable) path.cadlag
  filter_upwards [j,path.leftDensity] with z hz hd
  exact (congrArg FiniteMeasure.toMeasure hz.symm).trans hd


noncomputable def massInput (P : Measure Ω) (μ : FiniteMeasure ℝ) (X : Paths.Process Ω) : Prop :=
  ∀ t : ℝ, 0 < t →
    Integrable (fun w => (X t.toNNReal w : Measure ℝ).real univ) P ∧
    (∫ w, (X t.toNNReal w : Measure ℝ).real univ ∂P) ≤ (μ : Measure ℝ).real univ

omit [IsProbabilityMeasure P] in
theorem gapAtTime (px : Paths.PathData P F α μ X u) (py : Paths.PathData P F α μ Y v)
    (mx : massInput P μ X) (my : massInput P μ Y) (hs : 0 < s) :
    Integrable (fun w => gap (X s.toNNReal w) (Y s.toNNReal w)) P ∧
      meanGap P (realPath X) (realPath Y) s ≤ 2 * (μ : Measure ℝ).real univ := by
  obtain ⟨a,ma,ca,ea⟩ := SHEClosed.Joint.continuous_slice px s hs
  obtain ⟨b,mb,cb,eb⟩ := SHEClosed.Joint.continuous_slice py s hs
  obtain ⟨ix,bx⟩ := mx s hs
  obtain ⟨iy,by'⟩ := my s hs
  have m0 : Measurable fun q : Ω × ℝ =>
      weight q.2 * |(a q.1 q.2 : ℝ) - b q.1 q.2| :=
    (weightTest.continuous.measurable.comp measurable_snd).mul
      (continuous_abs.measurable.comp ((NNReal.continuous_coe.measurable.comp ma).sub
      (NNReal.continuous_coe.measurable.comp mb)))
  have a0 : AEStronglyMeasurable (fun w => gap (X s.toNNReal w) (Y s.toNNReal w)) P := by
    refine (m0.stronglyMeasurable.integral_prod_right' (ν := volume)).aestronglyMeasurable.congr ?_
    filter_upwards [ea,eb] with w e d
    exact (gapDensity (ca w).measurable (cb w).measurable e d).2
  have i := (ix.add iy).mono' a0 (ae_of_all _ fun w =>
    (Real.norm_of_nonneg (gap_nonneg _ _)).trans_le (gapMassBound _ _))
  refine ⟨i,(integral_mono i (ix.add iy) (fun w => gapMassBound _ _)).trans ?_⟩
  rw [integral_add' ix iy,two_mul]
  exact add_le_add bx by'

set_option maxHeartbeats 560000 in
theorem jointGapIntegrable (px : Paths.PathData P F α μ X u) (py : Paths.PathData P F α μ Y v)
    (mx : massInput P μ X) (my : massInput P μ Y)
    {Q : Measure ℝ} [IsFiniteMeasure Q] {f : ℝ → ℝ} (mf : Measurable f)
    (q : QuasiMeasurePreserving f Q (volume.restrict (Ioi 0))) :
    Integrable (fun z : Ω × ℝ =>
      gap (X (f z.2).toNNReal z.1) (Y (f z.2).toNNReal z.1)) (P.prod Q) := by
  let L (z : Ω × ℝ) := gap (X (f z.2).toNNReal z.1) (Y (f z.2).toNNReal z.1)
  have a : AEStronglyMeasurable L (P.prod Q) := by
    have g : Measurable (fun p : (Ω × ℝ) × ℝ => (((f p.1.2).toNNReal,p.1.1),p.2)) := by fun_prop
    have m0 : Measurable (fun p : (Ω × ℝ) × ℝ =>
        weight p.2 * |(u (f p.1.2).toNNReal p.1.1 p.2 : ℝ) - v (f p.1.2).toNNReal p.1.1 p.2|) :=
      (weightTest.continuous.measurable.comp measurable_snd).mul
        (continuous_abs.measurable.comp (((ambientField px.predictable).comp g).sub
          ((ambientField py.predictable).comp g)))
    refine (m0.stronglyMeasurable.integral_prod_right' (ν := volume)).aestronglyMeasurable.congr ?_
    filter_upwards [timeProductAE mf q (jointCurrent px),timeProductAE mf q (jointCurrent py)] with z e d
    exact (gapDensity (fieldSlice px.predictable (f z.2).toNNReal z.1)
      (fieldSlice py.predictable (f z.2).toNNReal z.1) e d).2
  have good : ∀ᵐ r ∂Q, 0 < f r := q.ae (ae_restrict_mem measurableSet_Ioi)
  apply (integrable_prod_iff' a).mpr
  refine ⟨good.mono (fun r hr => (gapAtTime px py mx my hr).1),?_⟩
  refine (integrable_const (2 * (μ : Measure ℝ).real univ)).mono'
    (a.norm.comp_quasiMeasurePreserving Measure.measurePreserving_swap.quasiMeasurePreserving).integral_prod_right' ?_
  filter_upwards [good] with r hr
  simp only [L,Real.norm_of_nonneg (gap_nonneg _ _)]
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => gap_nonneg _ _)]
  exact (gapAtTime px py mx my hr).2

theorem gapOnSlab (px : Paths.PathData P F α μ X u) (py : Paths.PathData P F α μ Y v)
    (mx : massInput P μ X) (my : massInput P μ Y) (hs : 0 < s) (hh : 0 < h) :
    Integrable (slabGap X Y s h) (P.prod slabTime) := by
  have := slabTimeProb
  have q : QuasiMeasurePreserving (fun r : ℝ => s+h*r) volume volume :=
    (measurePreserving_add_left volume s).quasiMeasurePreserving.comp
      (Measure.quasiMeasurePreserving_smul volume hh.ne')
  exact jointGapIntegrable px py mx my (f := fun r => s+h*r) (by fun_prop)
    (q.restrict fun r hr => add_pos_of_pos_of_nonneg hs (mul_nonneg hh.le hr.1))

theorem gapLocally (px : Paths.PathData P F α μ X u) (py : Paths.PathData P F α μ Y v)
    (mx : massInput P μ X) (my : massInput P μ Y) :
    LocallyIntegrableOn (meanGap P (realPath X) (realPath Y)) (Ioi 0) := by
  refine (locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed).mpr ?_
  intro K sub Kc
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using Kc.measure_lt_top (μ := volume)⟩
  exact (jointGapIntegrable px py mx my (Q := volume.restrict K)
    measurable_id ((QuasiMeasurePreserving.id volume).restrict fun _ ht => sub ht)).integral_prod_right


/-- Precisely the wider weight for the supplied scale D. -/
noncomputable def wide (D : ℝ) (ν : FiniteMeasure ℝ) :=
  (∫ y, heatKernel D y ∂(ν : Measure ℝ)) ^ (1/4 : ℝ) *
    (1 + ∫ y, heatKernel 1 y ∂(ν : Measure ℝ)) ^ (-8 : ℝ)

noncomputable def weightInput (P : Measure Ω) (X : Paths.Process Ω)
    (k ρ D a b C : ℝ) : Prop :=
  ∀ l ∈ Icc a b, ∀ h : ℝ, 0 < h → h ≤ l → ∀ x,
    Integrable (atZoom (wide D) X k h l x) P ∧
      (∫ w, atZoom (wide D) X k h l x w ∂P) ≤ C * h^ρ

/-- Exactly the adjacent-scale conditional law needed for the spectral observable.
It is a local premise, not a theorem on the law of the shifted driver. -/
noncomputable def restartInput (P : Measure Ω) (F : Filtration ℝ≥0 m) (Φ : FiniteMeasure ℝ → ℝ)
    (X : Paths.Process Ω) (k ρ : ℝ) : Prop :=
  ∀ h l x : ℝ, 0 < h → 402*h ≤ l →
    P[atZoom Φ X k h l x | F (l-402*h).toNNReal] =ᵐ[P]
      fun w => (h/(402*h))^ρ * atZoom Φ X k (402*h) l x w

theorem atRight {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    {g : S → ℝ → T} (m : Measurable fun p : S × ℝ => g p.1 p.2) (x : ℝ) :
    Measurable fun s => g s x := m.comp (measurable_id.prodMk (measurable_const (a := x)))

theorem zoomApply {S : Type*} [MeasurableSpace S] {Y : S → FiniteMeasure ℝ}
    (mY : Measurable Y) (mΦ : Measurable Φ) (h k x : ℝ) :
    Measurable (fun w => Φ (zoomState (Y w) h k x)) :=
  mΦ.comp ((atRight (g := fun ν => zoomState ν h k) (zoomJoint h k) x).comp mY)

omit [IsProbabilityMeasure P] in
theorem observeBound (path : Paths.PathData P F α μ X u)
    (mΦ : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    {a b C : ℝ} (wi : weightInput P X k ρ 128 a b C)
    (hl : l ∈ Icc a b) (hh : 0 < h) (le : h ≤ l) (x : ℝ) :
    Integrable (atZoom Φ X k h l x) P ∧
    (∫ w, atZoom Φ X k h l x w ∂P) ≤ C * h^ρ := by
  obtain ⟨i,bnd⟩ := wi l hl h hh le x
  have mZ : Measurable (atZoom Φ X k h l x) :=
    zoomApply (Y := X (l-h).toNNReal) path.adapted.measurable mΦ h k x
  have d (w : Ω) : 0 ≤ atZoom Φ X k h l x w ∧
      atZoom Φ X k h l x w ≤ atZoom (wide 128) X k h l x w :=
    dom (zoomState (X (l-h).toNNReal w) h k x)
  have j := i.mono' mZ.aestronglyMeasurable
    (ae_of_all _ fun w => (Real.norm_of_nonneg (d w).1).trans_le (d w).2)
  exact ⟨j,(integral_mono j i fun w => (d w).2).trans bnd⟩

omit [IsProbabilityMeasure P] in
theorem affinityBound {f g : Ω → ℝ} {A B : ℝ} (hf : Integrable f P) (hg : Integrable g P)
    (pf : ∀ w, 0 ≤ f w) (pg : ∀ w, 0 ≤ g w) (hh : 0 < h)
    (bf : (∫ w, f w ∂P) ≤ A*h^ρ) (bg : (∫ w, g w ∂P) ≤ B*h^ρ) :
    0 ≤ affinity P h ρ f g ∧ affinity P h ρ f g ≤ A+B := by
  have b : (∫ w, Real.sqrt (f w * g w) ∂P) ≤ ∫ w, f w + g w ∂P := by
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => Real.sqrt_nonneg _)
      (hf.add hg) (ae_of_all _ fun w => ?_)
    exact Real.sqrt_le_iff.mpr ⟨add_nonneg (pf w) (pg w), by
      change f w * g w ≤ (f w + g w)^2
      nlinarith [mul_nonneg (pf w) (pg w),sq_nonneg (f w),sq_nonneg (g w)]⟩
  rw [integral_add hf hg] at b
  unfold affinity
  refine ⟨mul_nonneg (by positivity) (integral_nonneg fun _ => Real.sqrt_nonneg _),?_⟩
  rw [Real.rpow_neg hh.le,inv_mul_le_iff₀ (by positivity)]
  linarith

theorem leftSection {g : ℝ → ℝ → ℝ} (m : Measurable fun p : ℝ × ℝ => g p.1 p.2) (l : ℝ) :
    Measurable (g l) := m.comp ((measurable_const (a := l)).prodMk measurable_id)

theorem zoomArea (px : Paths.PathData P F α μ X u) (py : Paths.PathData P F α μ Y v)
    (mΦ : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    {a b C D : ℝ} (wx : weightInput P X k ρ 128 a b C)
    (wy : weightInput P Y k ρ 128 a b D)
    (hl : l ∈ Icc a b) (hh : 0 < h) (le : h ≤ l) :
    let B := fun x => weight x * zoomAffinity P Φ X Y k ρ h l x
    Integrable B ∧ 0 ≤ (∫ x, B x) ∧
      (∫ x, B x) ≤ (C+D) * ∫ x, weight x := by
  intro B
  have mB : Measurable B := weightTest.continuous.measurable.mul
    (leftSection (g := zoomAffinity P Φ X Y k ρ h) (zoomAffinityMeasurable px py mΦ k ρ h) l)
  have bnd (x : ℝ) : 0 ≤ B x ∧ B x ≤ (C+D) * weight x := by
    obtain ⟨i,f⟩ := observeBound px mΦ dom wx hl hh le x
    obtain ⟨j,g⟩ := observeBound py mΦ dom wy hl hh le x
    obtain ⟨p,r⟩ := affinityBound i j (fun w => (dom (zoomState (X (l-h).toNNReal w) h k x)).1)
      (fun w => (dom (zoomState (Y (l-h).toNNReal w) h k x)).1) hh f g
    have w : 0 ≤ weight x := (Real.exp_pos _).le
    exact ⟨mul_nonneg w p, (mul_le_mul_of_nonneg_left r w).trans_eq (mul_comm _ _)⟩
  have i := (weight_integrable.const_mul (C+D)).mono' mB.aestronglyMeasurable
    (ae_of_all _ fun x => (Real.norm_of_nonneg (bnd x).1).trans_le (bnd x).2)
  refine ⟨i,integral_nonneg fun x => (bnd x).1,?_⟩
  rw [← integral_const_mul]
  exact integral_mono i (weight_integrable.const_mul _) fun x => (bnd x).2

noncomputable def area (P : Measure Ω) (Φ : FiniteMeasure ℝ → ℝ)
    (X Y : Paths.Process Ω) (k ρ h l : ℝ) :=
  ∫ x, weight x * zoomAffinity P Φ X Y k ρ h l x

theorem areaIntegrable (px : Paths.PathData P F α μ X u) (py : Paths.PathData P F α μ Y v)
    (mΦ : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    {a b C D : ℝ} (wx : weightInput P X k ρ 128 a b C)
    (wy : weightInput P Y k ρ 128 a b D) (hh : 0 < h) (le : h ≤ a) :
    IntegrableOn (area P Φ X Y k ρ h) (Icc a b) := by
  have m0 : Measurable (fun p : ℝ × ℝ => weight p.2 * zoomAffinity P Φ X Y k ρ h p.1 p.2) :=
    (weightTest.continuous.measurable.comp measurable_snd).mul
      (zoomAffinityMeasurable px py mΦ k ρ h)
  refine (integrable_const ((C+D) * ∫ x, weight x)).mono'
    (m0.stronglyMeasurable.integral_prod_right' (ν := volume)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with l hl
  obtain ⟨_,p,q⟩ := zoomArea px py mΦ dom wx wy hl hh (le.trans hl.1)
  exact (Real.norm_of_nonneg p).trans_le q


noncomputable def zoomLoss (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (Φ : FiniteMeasure ℝ → ℝ) (X Y : Paths.Process Ω) (k ρ h l x : ℝ) :=
  defect P F (l-402*h).toNNReal ρ
    (atZoom Φ X k h l x) (atZoom Φ Y k h l x)
    (atZoom Φ X k (402*h) l x) (atZoom Φ Y k (402*h) l x)

noncomputable def expectedLoss (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (Φ : FiniteMeasure ℝ → ℝ) (X Y : Paths.Process Ω) (k ρ h l x : ℝ) :=
  ∫ w, zoomLoss P F Φ X Y k ρ h l x w ∂P

omit [IsProbabilityMeasure P] in
theorem zoomNonneg (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (X : Paths.Process Ω) (k h l x : ℝ) : 0 ≤ᵐ[P] atZoom Φ X k h l x :=
  ae_of_all P fun w => (dom (zoomState (X (l-h).toNNReal w) h k x)).1

theorem zoomDrop (px : Paths.PathData P F α μ X u) (py : Paths.PathData P F α μ Y v)
    (mΦ : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (rx : restartInput P F Φ X k ρ) (ry : restartInput P F Φ Y k ρ)
    {a b C D : ℝ} (wx : weightInput P X k ρ 128 a b C)
    (wy : weightInput P Y k ρ 128 a b D)
    (hl : l ∈ Icc a b) (hh : 0 < h) (le : 402*h ≤ l) :
    let L := fun x => weight x * expectedLoss P F Φ X Y k ρ h l x
    let B := fun v => area P Φ X Y k ρ v l
    Integrable L ∧ 0 ≤ B h ∧ B h ≤ B (402*h) ∧
      (∫ x, L x) / h^ρ = (402:ℝ)^ρ * (B (402*h)-B h) := by
  have h₀ : 0 < 402*h := by positivity
  have le' : h ≤ l := by linarith
  refine spatialDrop (F := F) (f := atZoom Φ X k h l) (g := atZoom Φ Y k h l)
    (a := atZoom Φ X k (402*h) l) (b := atZoom Φ Y k (402*h) l)
    (l-402*h).toNNReal hh ?_ (zoomArea px py mΦ dom wx wy hl h₀ le).1
    (zoomArea px py mΦ dom wx wy hl hh le').1
  filter_upwards with x
  exact ⟨(observeBound px mΦ dom wx hl hh le' x).1,(observeBound py mΦ dom wy hl hh le' x).1,
    (observeBound px mΦ dom wx hl h₀ le x).1,(observeBound py mΦ dom wy hl h₀ le x).1,
    zoomNonneg dom _ _ _ _ _,zoomNonneg dom _ _ _ _ _,zoomNonneg dom _ _ _ _ _,
    zoomNonneg dom _ _ _ _ _,rx h l x hh le,ry h l x hh le⟩

theorem scaleNext (n : ℕ) : 402 * scale (n+1) = scale n := by
  unfold scale
  rw [pow_succ]
  ring

theorem scalesSmall {a : ℝ} (ha : 0 < a) : ∀ᶠ n in atTop, 402 * scale n < a := by
  have t : Tendsto scale atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have s := t.const_mul (402:ℝ)
  rw [mul_zero] at s
  exact s.eventually (gt_mem_nhds ha)

theorem scalePos (n : ℕ) : 0 < scale n := by unfold scale; positivity

theorem shiftedTime {a b s : ℝ} (n : ℕ) (hs : s ∈ Icc a b) :
    s + 2*scale n ∈ Icc a (b+2) := by
  have p := scalePos n
  have u : scale n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  exact ⟨by linarith [hs.1],by linarith [hs.2]⟩

noncomputable def coarseArea (P : Measure Ω) (Φ : FiniteMeasure ℝ → ℝ)
    (X Y : Paths.Process Ω) (k ρ : ℝ) (N n : ℕ) :=
  area P Φ X Y k ρ (402*scale (max n N))

noncomputable def stepLoss (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (Φ : FiniteMeasure ℝ → ℝ) (X Y : Paths.Process Ω) (k ρ : ℝ) (n : ℕ) (s : ℝ) :=
  expectedLoss P F Φ X Y k ρ (scale n) (s+2*scale n)

theorem areaSequence (px : Paths.PathData P F α μ X u) (py : Paths.PathData P F α μ Y v)
    (mΦ : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (rx : restartInput P F Φ X k ρ) (ry : restartInput P F Φ Y k ρ)
    {a b C D : ℝ} (ha : 0 < a) (wx : weightInput P X k ρ 128 a (b+2) C)
    (wy : weightInput P Y k ρ 128 a (b+2) D) :
    let L := stepLoss P F Φ X Y k ρ
    ∃ N : ℕ, let B := coarseArea P Φ X Y k ρ N
      (∀ n, IntegrableOn (B n) (Icc a (b+2))) ∧
      (∀ n, ∀ᵐ l ∂volume.restrict (Icc a (b+2)), 0 ≤ B n l) ∧
      (∀ n, ∀ᵐ l ∂volume.restrict (Icc a (b+2)), B (n+1) l ≤ B n l) ∧
      (∀ᶠ n in atTop, ∀ᵐ s ∂volume.restrict (Icc a b),
        (∫ x, weight x * L n s x) / scale n^ρ =
          (402:ℝ)^ρ * (B n (s+2*scale n) - B (n+1) (s+2*scale n))) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (scalesSmall ha)
  refine ⟨N,fun n => areaIntegrable px py mΦ dom wx wy
    (mul_pos (by norm_num) (scalePos _)) (hN _ (le_max_right n N)).le,?_,?_,?_⟩
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Icc] with l hl
    exact (zoomArea px py mΦ dom wx wy hl (mul_pos (by norm_num) (scalePos (max n N)))
      ((hN _ (le_max_right n N)).le.trans hl.1)).2.1
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Icc] with l hl
    unfold coarseArea
    by_cases hn : N ≤ n
    · rw [max_eq_left hn,max_eq_left (show N ≤ n+1 by omega),scaleNext]
      exact (zoomDrop px py mΦ dom rx ry wx wy hl (scalePos n) ((hN n hn).le.trans hl.1)).2.2.1
    · rw [max_eq_right (show n ≤ N by omega),max_eq_right (show n+1 ≤ N by omega)]
  · filter_upwards [eventually_ge_atTop N] with n hn
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    unfold coarseArea
    rw [max_eq_left hn,max_eq_left (show N ≤ n+1 by omega),scaleNext]
    have hl := shiftedTime n hs
    exact (zoomDrop px py mΦ dom rx ry wx wy hl (scalePos n) ((hN n hn).le.trans hl.1)).2.2.2


theorem lossTransportIntegrable {a b : ℝ} (ab : a < b)
    {B L : ℕ → ℝ → ℝ} (ib : ∀ n, IntegrableOn (B n) (Icc a (b+2)))
    (id : ∀ᶠ n in atTop, ∀ᵐ s ∂volume.restrict (Icc a b), L n s / scale n^ρ =
      (402:ℝ)^ρ * (B n (s+2*scale n) - B (n+1) (s+2*scale n))) :
    ∀ᶠ n in atTop, IntegrableOn (L n) (Icc a b) := by
  filter_upwards [id] with n hn
  let d := 2*scale n
  have dh : 0 ≤ d := mul_nonneg (by norm_num) (scalePos n).le
  have du : d ≤ 2 := mul_le_of_le_one_right (by norm_num)
    (pow_le_one₀ (by norm_num) (by norm_num))
  have sub : Icc (a+d) (b+d) ⊆ Icc a (b+2) := Icc_subset_Icc (by linarith) (by linarith)
  have shift : IntegrableOn (fun s => B n (s+d) - B (n+1) (s+d)) (Icc a b) := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le ab.le).mp
    apply (IntervalIntegrable.comp_add_right_iff (f := fun t => B n t - B (n+1) t) (c := d)).mpr
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : a+d ≤ b+d)).mpr
      (((ib n).sub (ib (n+1))).mono_set sub)
  have j : Integrable (fun s => B n (s+d) - B (n+1) (s+d)) (volume.restrict (Icc a b)) := shift
  refine ((j.const_mul ((402:ℝ)^ρ)).mul_const (scale n^ρ)).congr ?_
  filter_upwards [hn] with s hs
  exact ((div_eq_iff (Real.rpow_pos_of_pos (scalePos n) ρ).ne').mp hs).symm

/-- The initial states of the comparison slab use scale h at time s-400h.
The same expression is a zoom of terminal time s-399h. -/
noncomputable def startWeight (X : Paths.Process Ω) (k h s x : ℝ) :=
  atZoom (wide (256*402)) X k h (s-399*h) x

omit m in
theorem startWeight_eq (X : Paths.Process Ω) (k h s x : ℝ) (w : Ω) :
    startWeight X k h s x w =
      wide (256*402) (zoomState (X (s-400*h).toNNReal w) h k x) := by
  unfold startWeight atZoom
  rw [show s-399*h-h = s-400*h by ring]

noncomputable def localInput (P : Measure Ω) (F : Filtration ℝ≥0 m) (Φ : FiniteMeasure ℝ → ℝ)
    (X Y : Paths.Process Ω) (k ρ : ℝ) (E : ℕ → ℝ → ℝ → Ω → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ n, ∀ᵐ s ∂volume.restrict (Ioi (400*scale n)), ∀ᵐ x,
    ∀ᵐ w ∂P, max (E n s x w) 0 ≤
      ε * (startWeight X k (scale n) s x w + startWeight Y k (scale n) s x w) +
      K * zoomLoss P F Φ X Y k ρ (scale n) (s+2*scale n) x w

noncomputable def errorInput (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (X Y : Paths.Process Ω) (u v : Paths.Field Ω) (k : ℝ)
    (E : ℕ → ℝ → ℝ → Ω → ℝ) : Prop :=
  ∀ n, Measurable (fun p : (ℝ × ℝ) × Ω => E n p.1.1 p.1.2 p.2) ∧
    ∀ᵐ s ∂volume.restrict (Ioi (400*scale n)), ∀ᵐ x,
      E n s x =ᵐ[P] P[rawError X Y u v s (scale n) k x | F (s-400*scale n).toNNReal]

theorem lossLocalBound (px : Paths.PathData P F α μ X u) (py : Paths.PathData P F α μ Y v)
    (mΦ : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (rx : restartInput P F Φ X k ρ) (ry : restartInput P F Φ Y k ρ)
    {a b C D U V ε K : ℝ} (wx : weightInput P X k ρ 128 a (b+2) C)
    (wy : weightInput P Y k ρ 128 a (b+2) D)
    (ux : weightInput P X k ρ (256*402) (a/2) (b+2) U)
    (uy : weightInput P Y k ρ (256*402) (a/2) (b+2) V)
    {n : ℕ} (hs : s ∈ Icc a b) (small : 402*scale n < a/2)
    (he : 0 < ε) (E : ℝ → Ω → ℝ)
    (localEst : ∀ᵐ x, ∀ᵐ w ∂P, max (E x w) 0 ≤
      ε*(startWeight X k (scale n) s x w + startWeight Y k (scale n) s x w) +
        K*zoomLoss P F Φ X Y k ρ (scale n) (s+2*scale n) x w) :
    let L := stepLoss P F Φ X Y k ρ n s
    Integrable (fun x => weight x * L x) ∧
      ∀ᵐ x, (∫ w, max (E x w) 0 ∂P) ≤ ε*(U+V)*scale n^ρ + K*L x := by
  let t := s+2*scale n
  have hl : t ∈ Icc a (b+2) := shiftedTime n hs
  have hh := scalePos n
  have h₀ : 0 < 402*scale n := by positivity
  have le : 402*scale n ≤ t := by linarith [hl.1]
  have le' : scale n ≤ t := by linarith
  have su : s-399*scale n ∈ Icc (a/2) (b+2) := ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have sv : scale n ≤ s-399*scale n := by linarith [su.1]
  refine ⟨(zoomDrop px py mΦ dom rx ry wx wy hl hh le).1,?_⟩
  filter_upwards [localEst] with x hx
  obtain ⟨i,f⟩ := ux _ su _ hh sv x
  obtain ⟨j,g⟩ := uy _ su _ hh sv x
  have iL : Integrable (zoomLoss P F Φ X Y k ρ (scale n) t x) P :=
    (zoomDefect (observeBound px mΦ dom wx hl hh le' x).1
      (observeBound py mΦ dom wy hl hh le' x).1
      (observeBound px mΦ dom wx hl h₀ le x).1
      (observeBound py mΦ dom wy hl h₀ le x).1
      (zoomNonneg dom _ _ _ _ _) (zoomNonneg dom _ _ _ _ _)
      (zoomNonneg dom _ _ _ _ _) (zoomNonneg dom _ _ _ _ _)
      (t-402*scale n).toNNReal hh (rx _ _ x hh le) (ry _ _ x hh le)).1
  have z := integral_mono_of_nonneg (ae_of_all P fun w => le_max_right (E x w) 0)
    (((i.add j).const_mul ε).add (iL.const_mul K)) hx
  rw [integral_add' ((i.add j).const_mul ε) (iL.const_mul K),integral_const_mul,
    integral_const_mul,integral_add' i j] at z
  refine z.trans (add_le_add_left ?_ _)
  exact (mul_le_mul_of_nonneg_left (add_le_add f g) he.le).trans_eq (by ring)


noncomputable def weightFamily (P : Measure Ω) (X : Paths.Process Ω) (k ρ : ℝ) : Prop :=
  ∀ a b D : ℝ, 0 < a → a < b → 128 ≤ D → ∃ C : ℝ, 0 < C ∧ weightInput P X k ρ D a b C

noncomputable def variationInput (P : Measure Ω) (μ : FiniteMeasure ℝ)
    (X : Paths.Process Ω) : Prop :=
  (∀ᶠ t in 𝓝[>] (0:ℝ), Integrable
    (fun w => variationMass (X t.toNNReal w) (heatReference μ t)) P) ∧
  Tendsto (fun t : ℝ => ∫ w, variationMass (X t.toNNReal w) (heatReference μ t) ∂P)
    (𝓝[>] 0) (𝓝 0)

theorem positiveMeasurable {E : ℕ → ℝ → ℝ → Ω → ℝ} (ei : errorInput P F X Y u v k E) (n : ℕ) :
    Measurable (spatialError P E n) ∧
    ∀ s, Measurable (fun x => weight x * ∫ w, max (E n s x w) 0 ∂P) := by
  have a : Measurable (fun p : ℝ × ℝ => weight p.2 * ∫ w, max (E n p.1 p.2 w) 0 ∂P) :=
    (weightTest.continuous.measurable.comp measurable_snd).mul
      (((ei n).1.max (measurable_const (a := 0))).stronglyMeasurable.integral_prod_right'
        (ν := P)).measurable
  exact ⟨(a.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable,
    fun s => leftSection (g := fun s x => weight x * ∫ w, max (E n s x w) 0 ∂P) a s⟩

omit [IsProbabilityMeasure P] in
theorem positiveIntegrable (E : ℝ → Ω → ℝ) (L : ℝ → ℝ) (C K : ℝ)
    (mE : Measurable (fun x => weight x * ∫ w, max (E x w) 0 ∂P))
    (iL : Integrable (fun x => weight x * L x))
    (b : ∀ᵐ x, (∫ w, max (E x w) 0 ∂P) ≤ C + K * L x) :
    Integrable (fun x => weight x * ∫ w, max (E x w) 0 ∂P) := by
  refine ((weight_integrable.const_mul C).add (iL.const_mul K)).mono'
    mE.aestronglyMeasurable ?_
  filter_upwards [b] with x hx
  have w : 0 ≤ weight x := (Real.exp_pos _).le
  simp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (mul_nonneg w (integral_nonneg fun o => le_max_right (E x o) 0))]
  exact (mul_le_mul_of_nonneg_left hx w).trans_eq (by ring)

theorem windowBounds (px : Paths.PathData P F α μ X u) (py : Paths.PathData P F α μ Y v)
    (mΦ : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (rx : restartInput P F Φ X k ρ) (ry : restartInput P F Φ Y k ρ)
    (wx : weightFamily P X k ρ) (wy : weightFamily P Y k ρ)
    {E : ℕ → ℝ → ℝ → Ω → ℝ} (ei : errorInput P F X Y u v k E)
    (localEst : localInput P F Φ X Y k ρ E) {a b : ℝ} (ha : 0 < a) (ab : a < b) :
    let L := stepLoss P F Φ X Y k ρ
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ᶠ n in atTop,
      ∀ᵐ s ∂volume.restrict (Icc a b),
        Integrable (fun x => weight x * L n s x) ∧
        Integrable (fun x => weight x * ∫ w, max (E n s x w) 0 ∂P) ∧
        ∀ᵐ x, (∫ w, max (E n s x w) 0 ∂P) ≤ ε*C*scale n^ρ + K*L n s x := by
  obtain ⟨_,_,ix⟩ := wx a (b+2) 128 ha (by linarith) le_rfl
  obtain ⟨_,_,iy⟩ := wy a (b+2) 128 ha (by linarith) le_rfl
  obtain ⟨U,p,ux⟩ := wx (a/2) (b+2) (256*402) (by linarith) (by linarith) (by norm_num)
  obtain ⟨V,q,uy⟩ := wy (a/2) (b+2) (256*402) (by linarith) (by linarith) (by norm_num)
  refine ⟨U+V,add_pos p q,?_⟩
  intro ε he
  obtain ⟨K,e⟩ := localEst ε he
  refine ⟨K,?_⟩
  filter_upwards [scalesSmall (half_pos ha)] with n hn
  have sub : Icc a b ⊆ Ioi (400*scale n) :=
    fun _ hs => show 400*scale n < _ by linarith [hs.1,scalePos n]
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae_restrict_of_subset sub (e n)] with s hs h
  obtain ⟨i,r⟩ := lossLocalBound px py mΦ dom rx ry ix iy ux uy hs hn he (E n s) h
  exact ⟨i,positiveIntegrable (E n s) _ _ _ ((positiveMeasurable ei n).2 s) i r,r⟩

/-- Conditional analytic closure. The exact per-solution restart, weight,
mass and initial estimates and the local stochastic error estimate stay visible.
All signed comparison, integrated defect and limiting steps are proved here. -/
theorem criticalFromMarginals (ha : 1 < α) (ha' : α ≤ 2)
    (hg : 1 / α ≤ γ) (hg' : γ < 1) (hr : 0 < ρ) (hr' : ρ < 1/2)
    (hμ : μ ≠ 0) (px : Paths.PathData P F α μ X u) (py : Paths.PathData P F α μ Y v)
    (dim : 1 - 2 * ρ ≤ (3 - α) / (α * (1 - γ)) - 1)
    (mΦ : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (mx : massInput P μ X) (my : massInput P μ Y)
    (vx : variationInput P μ X) (vy : variationInput P μ Y)
    (rx : restartInput P F Φ X (SHEClosed.Joint.scaling α γ) ρ)
    (ry : restartInput P F Φ Y (SHEClosed.Joint.scaling α γ) ρ)
    (wx : weightFamily P X (SHEClosed.Joint.scaling α γ) ρ)
    (wy : weightFamily P Y (SHEClosed.Joint.scaling α γ) ρ)
    (E : ℕ → ℝ → ℝ → Ω → ℝ)
    (ei : errorInput P F X Y u v (SHEClosed.Joint.scaling α γ) E)
    (localEst : localInput P F Φ X Y (SHEClosed.Joint.scaling α γ) ρ E) :
    ∀ᵐ w ∂P, ∀ t, X t w = Y t w := by
  let k := SHEClosed.Joint.scaling α γ
  refine signedCollapse ha ha' hg hg' hr hr' hμ px py dim ?_ (gapLocally px py mx my)
    (initialByVariation vx.1 vy.1 vx.2 vy.2) E ?_ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (gapAtTime px py mx my ht).1
  · intro a b ha ab
    obtain ⟨C,p,w⟩ := windowBounds px py mΦ dom rx ry wx wy ei localEst ha ab
    obtain ⟨K,z⟩ := w 1 zero_lt_one
    filter_upwards [z,scalesSmall ha] with n hn hn'
    have sub : Icc a b ⊆ Ioi (400*scale n) :=
      fun _ hs => show 400*scale n < _ by linarith [hs.1,scalePos n]
    filter_upwards [hn,ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae_restrict_of_subset sub (ei n).2] with s hE hs e
    have sp := ha.trans_le hs.1
    obtain ⟨i,j,d,c,z⟩ := signedIdentity px py (scalePos n) (show 400*scale n < s from sub hs)
      k (gapAtTime px py mx my sp).1 (gapOnSlab px py mx my sp (scalePos n)) (E n s) e
    exact ⟨i,j,d,hE.2.1,c,z⟩
  · intro a b ha ab
    obtain ⟨_,_,ix⟩ := wx a (b+2) 128 ha (by linarith) le_rfl
    obtain ⟨_,_,iy⟩ := wy a (b+2) 128 ha (by linarith) le_rfl
    obtain ⟨N,ib,pos,mono,tel⟩ := areaSequence px py mΦ dom rx ry ha ix iy
    obtain ⟨C,p,w⟩ := windowBounds px py mΦ dom rx ry wx wy ei localEst ha ab
    let L := stepLoss P F Φ X Y k ρ
    refine ⟨L,coarseArea P Φ X Y k ρ N,C,p,ib,pos,mono,tel,?_⟩
    intro ε he
    obtain ⟨K,z⟩ := w ε he
    refine ⟨K,?_⟩
    have it := lossTransportIntegrable (ρ := ρ) (L := fun n s => ∫ x, weight x * L n s x) ab ib tel
    filter_upwards [it,z] with n i hn
    obtain ⟨a1,a2⟩ := positiveMeasurable ei n
    exact ⟨i,a1.aestronglyMeasurable,
      hn.mono (fun s hs => ⟨hs.1,(a2 s).aestronglyMeasurable,hs.2.2⟩)⟩


universe w

/-- Original Gaussian pathwise-uniqueness predicate, conditional on the
remaining one-solution and same-white-noise estimates. -/
theorem gaussianCritical (hg : 1 / (2:ℝ) ≤ γ) (hg' : γ < 1)
    (hr : 0 < ρ) (hr' : ρ < 1/2) (hμ : μ ≠ 0)
    (dim : 1 - 2 * ρ ≤ (3 - 2) / (2 * (1 - γ)) - 1)
    (mΦ : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (marginal : ∀ {S : Type w} [mS : MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]
      {G : Filtration ℝ≥0 mS} [G.IsRightContinuous] [G.IsComplete Q] (W : WhiteNoise Q G)
      {A : Paths.Process S} {a : Paths.Field S}, Gaussian.Solution W γ μ A a →
        massInput Q μ A ∧ variationInput Q μ A ∧
        restartInput Q G Φ A (SHEClosed.Joint.scaling 2 γ) ρ ∧
        weightFamily Q A (SHEClosed.Joint.scaling 2 γ) ρ)
    (compare : ∀ {S : Type w} [mS : MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]
      {G : Filtration ℝ≥0 mS} [G.IsRightContinuous] [G.IsComplete Q] (W : WhiteNoise Q G)
      {A B : Paths.Process S} {a b : Paths.Field S},
      Gaussian.Solution W γ μ A a → Gaussian.Solution W γ μ B b →
        ∃ E, errorInput Q G A B a b (SHEClosed.Joint.scaling 2 γ) E ∧
          localInput Q G Φ A B (SHEClosed.Joint.scaling 2 γ) ρ E) :
    Gaussian.PathwiseUnique.{w} γ μ := by
  intro S mS Q iQ G r c W A B a b ha hb
  obtain ⟨mx,vx,rx,wx⟩ := marginal W ha
  obtain ⟨my,vy,ry,wy⟩ := marginal W hb
  obtain ⟨E,e,h⟩ := compare W ha hb
  exact criticalFromMarginals (by norm_num : (1:ℝ) < 2) le_rfl hg hg' hr hr' hμ ha.paths hb.paths
    dim mΦ dom mx my vx vy rx ry wx wy E e h

/-- Original stable pathwise-uniqueness predicate, with the same marked PRM
in the comparison. The theorem also supplies the equivalent nonlocal formulation. -/
theorem stableCritical (a : Stable.Index) (hg : 1 / a.val ≤ γ) (hg' : γ < 1)
    (hr : 0 < ρ) (hr' : ρ < 1/2) (hμ : μ ≠ 0)
    (dim : 1 - 2 * ρ ≤ (3 - a.val) / (a.val * (1 - γ)) - 1)
    (mΦ : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (marginal : ∀ {S : Type w} [mS : MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]
      {G : Filtration ℝ≥0 mS} [G.IsRightContinuous] [G.IsComplete Q] (D : Stable.MarkedPRM a Q G)
      {A : Paths.Process S} {u : Paths.Field S}, Stable.LocalSolution D γ μ A u →
        massInput Q μ A ∧ variationInput Q μ A ∧
        restartInput Q G Φ A (SHEClosed.Joint.scaling a.val γ) ρ ∧
        weightFamily Q A (SHEClosed.Joint.scaling a.val γ) ρ)
    (compare : ∀ {S : Type w} [mS : MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]
      {G : Filtration ℝ≥0 mS} [G.IsRightContinuous] [G.IsComplete Q] (D : Stable.MarkedPRM a Q G)
      {A B : Paths.Process S} {u v : Paths.Field S},
      Stable.LocalSolution D γ μ A u → Stable.LocalSolution D γ μ B v →
        ∃ E, errorInput Q G A B u v (SHEClosed.Joint.scaling a.val γ) E ∧
          localInput Q G Φ A B (SHEClosed.Joint.scaling a.val γ) ρ E) :
    Stable.SameNoise.{w} a γ μ true ∧ Stable.SameNoise.{w} a γ μ false := by
  suffices z : Stable.SameNoise.{w} a γ μ true from ⟨z,(Stable.sameNoise_iff a γ μ).mp z⟩
  intro S mS Q iQ G r c D A B u v ha hb
  simp only [ite_true] at ha hb
  obtain ⟨mx,vx,rx,wx⟩ := marginal D ha
  obtain ⟨my,vy,ry,wy⟩ := marginal D hb
  obtain ⟨E,e,h⟩ := compare D ha hb
  exact criticalFromMarginals a.property.1 a.property.2.le hg hg' hr hr' hμ ha.paths hb.paths
    dim mΦ dom mx my vx vy rx ry wx wy E e h

end CriticalGeometry
