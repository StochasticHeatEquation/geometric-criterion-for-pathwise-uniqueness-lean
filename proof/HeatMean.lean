import QuarterHeat

/- Extend the sectionwise first moment on the open future to the heat
martingale strictly before its pole. All times and filtrations stay fixed.
The output time used in the Fubini step is chosen after both restarts. -/
open MeasureTheory Set Filter Unified SheTheorem
open scoped Topology NNReal ENNReal
namespace CriticalGeometry

theorem shiftedMeas {r : ℝ} (hr : 0 < r) :
    Measurable fun p : FiniteMeasure ℝ × ℝ => HeatStart.evolve p.1 r p.2 := by
  have h := (heatMomentMeas hr).comp (zoomJoint 1 0)
  have e (p : FiniteMeasure ℝ × ℝ) :
      heatMoment (zoomState p.1 1 0 p.2) r = HeatStart.evolve p.1 r p.2 := by
    have k := heatZoom p.1 zero_lt_one hr 0 p.2 0
    simp only [zero_sub,heatKernel_neg,mul_zero,add_zero,Real.one_rpow,one_mul] at k
    exact k
  simp only [Function.comp_def,e] at h
  exact h

theorem shiftedBound (ν : FiniteMeasure ℝ) {r : ℝ} (hr : 0 < r) (z : ℝ) :
    HeatStart.evolve ν r z ≤ (ν : Measure ℝ).real univ * heatKernel r 0 := by
  simpa only [HeatStart.evolve,integral_const,smul_eq_mul] using
    integral_mono (HeatStart.slice_integrable ν hr z) (integrable_const (heatKernel r 0))
      (fun y => heatKernel_le_at_zero hr (z-y))

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {α a b t d r : ℝ} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    {u : Paths.Field Ω} {E : Set Ω}

theorem evolvedMeas (path : Paths.PathData P F α μ X u) (a : ℝ) (hr : 0 < r) (z : ℝ) :
    Measurable[F a.toNNReal] (fun w => HeatStart.evolve (X a.toNNReal w) r z) :=
  (atRight (g:=fun ν => HeatStart.evolve ν r) (shiftedMeas hr) z).comp (path.adapted a.toNNReal)

theorem evolvedInt (path : Paths.PathData P F α μ X u) (mass : massInput P μ X)
    (ha : 0 < a) (hr : 0 < r) (z : ℝ) :
    Integrable (fun w => HeatStart.evolve (X a.toNNReal w) r z) P := by
  refine ((mass a ha).1.mul_const (heatKernel r 0)).mono'
    ((evolvedMeas path a hr z).mono (F.le _) le_rfl).aestronglyMeasurable ?_
  filter_upwards with w
  rw [Real.norm_of_nonneg (HeatStart.nonneg _ _ _)]
  exact shiftedBound _ hr z

variable [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
theorem heatProductInt (path : Paths.PathData P F α μ X u) (mass : massInput P μ X)
    (ha : 0 < a) (hr : 0 < r) (hd : 0 < d) (z : ℝ) :
    Integrable (fun p : Ω × ℝ => heatKernel r (z-p.2) *
      HeatStart.evolve (X a.toNNReal p.1) d p.2) (P.prod volume) := by
  have h : Measurable (fun p : Ω × ℝ => HeatStart.evolve (X a.toNNReal p.1) d p.2) :=
    by simpa only [one_mul] using measurablePairComp (Y := X a.toNNReal) path.adapted.measurable
        (f := fun ν => HeatStart.evolve ν d) (shiftedMeas hd) 1
  have i : Integrable (fun p : Ω × ℝ => HeatStart.evolve (X a.toNNReal p.1) d p.2)
      (P.prod volume) := by
    apply (integrable_prod_iff h.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ fun w => HeatStart.integrable (X a.toNNReal w) hd,?_⟩
    simp only [Real.norm_of_nonneg (HeatStart.nonneg _ _ _),HeatStart.mass _ hd]
    exact (mass a ha).1
  have c : Measurable fun p : Ω × ℝ => heatKernel r (z-p.2) := by
    exact (continuous_heatKernel hr).measurable.comp (measurable_const.sub measurable_snd)
  refine (i.const_mul (heatKernel r 0)).mono' (c.mul h).aestronglyMeasurable ?_
  filter_upwards with p
  rw [Real.norm_of_nonneg (mul_nonneg (heatKernel_nonneg _ _) (HeatStart.nonneg _ _ _))]
  exact mul_le_mul_of_nonneg_right (heatKernel_le_at_zero hr _) (HeatStart.nonneg _ _ _)

theorem heatEventSwap (path : Paths.PathData P F α μ X u) (mass : massInput P μ X)
    (ha : 0 < a) (hr : 0 < r) (hd : 0 < d) (z : ℝ) (E : Set Ω) :
    (∫ w in E, HeatStart.evolve (X a.toNNReal w) (r+d) z ∂P) =
      ∫ y, heatKernel r (z-y) * ∫ w in E, HeatStart.evolve (X a.toNNReal w) d y ∂P := by
  simp_rw [← HeatStart.semigroup _ hr hd]
  rw [integral_integral_swap (f := fun w y => heatKernel r (z-y) * HeatStart.evolve (X a.toNNReal w) d y)
    ((heatProductInt path mass ha hr hd z).mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl))]
  simp_rw [integral_const_mul]

theorem positiveHeatEvent (path : Paths.PathData P F α μ X u) (mass : massInput P μ X)
    (first : firstMomentInput P F X u) (ha : 0 < a) (ab : a ≤ b) (hr : 0 < r)
    (z : ℝ) (ms : MeasurableSet[F a.toNNReal] E) :
    (∫ w in E, HeatStart.evolve (X a.toNNReal w) (b-a+r) z ∂P) =
      ∫ w in E, HeatStart.evolve (X b.toNNReal w) r z ∂P := by
  have hb := ha.trans_le ab
  have h := (Measure.ae_ae_of_ae_prod (first a ha)).and (Measure.ae_ae_of_ae_prod (first b hb))
  obtain ⟨t,ht,ea,eb⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (IsOpen.measure_pos volume isOpen_Ioo (nonempty_Ioo.mpr (lt_add_of_pos_right b hr))).ne'
    (ae_restrict_of_ae h)
  have ta : 0 < t-a := sub_pos.mpr (ab.trans_lt ht.1)
  have tb : 0 < t-b := sub_pos.mpr ht.1
  have tp : 0 < b+r-t := sub_pos.mpr ht.2
  have mb : MeasurableSet[F b.toNNReal] E := F.mono (Real.toNNReal_le_toNNReal ab) _ ms
  rw [show b-a+r = (b+r-t)+(t-a) by ring,heatEventSwap path mass ha tp ta]
  conv_rhs => rw [show r = (b+r-t)+(t-b) by ring,heatEventSwap path mass hb tp tb]
  refine integral_congr_ae ?_
  filter_upwards [ea,eb] with y ya yb
  obtain ⟨i,ca⟩ := ya (ab.trans_lt ht.1)
  obtain ⟨j,cb⟩ := yb ht.1
  have eq := (setIntegral_condExp (F.le _) i ms).trans (setIntegral_condExp (F.le _) j mb).symm
  rw [integral_congr_ae (ae_restrict_of_ae ca),integral_congr_ae (ae_restrict_of_ae cb)] at eq
  exact congrArg (heatKernel (b+r-t) (z-y) * ·) eq


theorem referenceHeat (μ : FiniteMeasure ℝ) (ha : 0 < a) (h : 0 < b-a+r) (z : ℝ) :
    ∃ g : ℝ → ℝ≥0, Measurable g ∧ (heatReference μ a : Measure ℝ) = Paths.densityMeasure g ∧
    HeatStart.evolve (heatReference μ a) (b-a+r) z = HeatStart.evolve μ (b+r) z := by
  let g (y : ℝ) := (HeatStart.evolve μ a y).toNNReal
  have c : Measurable (HeatStart.evolve μ a) := (continuous_iff_continuousAt.mpr fun y =>
    (HeatStart.joint_continuous μ ha y).comp_of_eq (continuous_const.prodMk continuous_id).continuousAt rfl).measurable
  have mg : Measurable g := c.real_toNNReal
  have md : (heatReference μ a : Measure ℝ) = Paths.densityMeasure g := by
    unfold heatReference
    erw [dite_eq_left ha]
    rfl
  have ref : HeatStart.evolve (heatReference μ a) (b-a+r) z = HeatStart.evolve μ (b+r) z := by
    rw [HeatStart.evolve,md,Paths.densityMeasure,integral_withDensity_eq_integral_smul mg]
    simp only [g,NNReal.smul_def,Real.coe_toNNReal _ (HeatStart.nonneg _ _ _),smul_eq_mul]
    simpa only [mul_comm,show b-a+r+a = b+r by ring] using HeatStart.semigroup μ h ha z
  exact ⟨g,mg,md,ref⟩

omit [IsProbabilityMeasure P] in
theorem heatDistanceInit (path : Paths.PathData P F α μ X u)
    (ha : 0 < a) (ab : a ≤ b) (hr : 0 < r) (z : ℝ) :
    ∀ᵐ w ∂P, |HeatStart.evolve (X a.toNNReal w) (b-a+r) z - HeatStart.evolve μ (b+r) z| ≤
      variationMass (X a.toNNReal w) (heatReference μ a) * heatKernel r 0 := by
  have h : 0 < b-a+r := by linarith
  obtain ⟨g,mg,md,ref⟩ := referenceHeat μ ha h z
  have ker : heatKernel (b-a+r) 0 ≤ heatKernel r 0 := by
    simp only [heatKernel,ite_eq_left hr,ite_eq_left h,zero_pow (by decide : 2 ≠ 0),neg_zero,
      zero_div,Real.exp_zero,mul_one]
    exact inv_anti₀ (by positivity) (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (by linarith : r ≤ b-a+r) (by positivity)))
  obtain ⟨f,mf,cf,ef⟩ := SHEClosed.Joint.continuous_slice path a ha
  filter_upwards [ef] with w ew
  rw [← ref]
  let V := variationState (X a.toNNReal w) (heatReference μ a)
  have v : (V : Measure ℝ).real univ = variationMass (X a.toNNReal w) (heatReference μ a) := rfl
  have p := shiftedBound V h z
  rw [v] at p
  have q := absoluteHeatDifference (ν := X a.toNNReal w) (ξ := heatReference μ a)
    (cf w).measurable mg ew md h z
  exact q.trans (p.trans (mul_le_mul_of_nonneg_left ker measureReal_nonneg))


theorem initialHeatEvent (path : Paths.PathData P F α μ X u) (mass : massInput P μ X)
    (first : firstMomentInput P F X u) (v : variationInput P μ X)
    (hb : 0 < b) (hr : 0 < r) (z : ℝ) (ms : MeasurableSet[F 0] E) :
    (∫ _w in E, HeatStart.evolve μ (b+r) z ∂P) =
      ∫ w in E, HeatStart.evolve (X b.toNNReal w) r z ∂P := by
  have lim := v.2.mul_const (heatKernel r 0)
  rw [zero_mul] at lim
  symm
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  refine ge_of_tendsto lim ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hb),v.1] with a ha ab i
  have ha : 0 < a := ha
  have ab : a ≤ b := le_of_lt ab
  have m : MeasurableSet[F a.toNNReal] E := F.mono (by positivity : (0:ℝ≥0) ≤ a.toNNReal) _ ms
  rw [← positiveHeatEvent path mass first ha ab hr z m,← integral_sub
    (evolvedInt path mass ha (show 0 < b-a+r by linarith) z).integrableOn (integrable_const _),
    ← integral_mul_const]
  refine abs_integral_le_integral_abs.trans ?_
  have j := ((evolvedInt path mass ha (show 0 < b-a+r by linarith) z).sub
    (integrable_const (HeatStart.evolve μ (b+r) z))).abs
  exact (integral_mono_ae j.integrableOn (i.mul_const (heatKernel r 0)).integrableOn
    (ae_restrict_of_ae (heatDistanceInit path ha ab hr z))).trans
    (setIntegral_le_integral (i.mul_const _) (ae_of_all _ fun _ =>
      mul_nonneg measureReal_nonneg (heatKernel_nonneg _ _)))

theorem meanOfFirst (path : Paths.PathData P F α μ X u) (mass : massInput P μ X)
    (first : firstMomentInput P F X u) (v : variationInput P μ X) : backwardHeat P F X := by
  intro a d r z ha hd hr
  have b := add_pos_of_nonneg_of_pos ha hd
  have i := evolvedInt path mass b hr z
  refine ⟨i,EventuallyEq.symm (ae_eq_condExp_of_forall_setIntegral_eq (F.le _) i ?_ ?_
    (evolvedMeas path a (add_pos hd hr) z).aestronglyMeasurable)⟩
  · intro S _ _
    rcases ha.eq_or_lt with h|h
    · subst a
      exact ((integrable_const (HeatStart.evolve μ (d+r) z)).congr
        (path.initial.mono fun w hw => by simp only [Real.toNNReal_zero,hw])).integrableOn
    exact (evolvedInt path mass h (add_pos hd hr) z).integrableOn
  · intro S ms _
    rcases ha.eq_or_lt with h|h
    · subst a
      simp only [Real.toNNReal_zero,zero_add] at ms ⊢
      refine Eq.trans (integral_congr_ae (ae_restrict_of_ae ?_)) (initialHeatEvent path mass first v hd hr z ms)
      filter_upwards [path.initial] with w hw
      rw [hw]
    simpa only [add_sub_cancel_left] using
      positiveHeatEvent path mass first h (le_add_of_nonneg_right hd.le) hr z ms

variable {Φ H : FiniteMeasure ℝ → ℝ} {γ T ρ β A B C M q : ℝ}

/-- This version reuses precisely the three heat and mass inputs of
the marginal comparison chain. The single higher-moment estimate,
spectral laws, covariance and scaled hit restart still remain open. -/
theorem fixedFromMeans (path : Paths.PathData P F α μ X u) (mΦ : Measurable Φ)
    (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν) (ht : 0 < T)
    (hr : 0 < ρ) (hr' : ρ < 1/2) (he : hitEstimates H C) (hb : 0 < β) (hb' : β < 1)
    (ratio : ∃ d : ℕ, β = (1/2:ℝ)^d) (low : positiveBoxes Φ)
    (step : powerSteps P F X (SHEClosed.Joint.scaling α γ) ρ T A)
    (half : halfInput P F Φ X (SHEClosed.Joint.scaling α γ) ρ T)
    (cov : covarianceInput P F Φ X (SHEClosed.Joint.scaling α γ) T)
    (drift : driftInput P F X (SHEClosed.Joint.scaling α γ) T β M)
    (hm : 0 < M) (hB : 0 ≤ B) (hq : 1 < q)
    (mass : massInput P μ X) (v : variationInput P μ X)
    (first : firstMomentInput P F X u)
    (power : backwardPower P F X (SHEClosed.Joint.scaling α γ) q B)
    (geometry : ∀ v : Ω → ℝ → ℝ≥0,
      Measurable (fun z : Ω × ℝ => v z.1 z.2) → (∀ o, Continuous (v o)) →
      (∀ᵐ o ∂P, (X T.toNNReal o : Measure ℝ) = Paths.densityMeasure (v o)) →
      hitLaw P F H X (SHEClosed.Joint.scaling α γ) ht
        (fun w => frontier {y | (v w y : ℝ) = 0})) :
    ∀ᵐ o ∂P, (∃ z : ℝ → ℝ≥0, Continuous z ∧
      (X T.toNNReal o : Measure ℝ) = Paths.densityMeasure z) ∧
      ∀ z : ℝ → ℝ≥0, Continuous z →
      (X T.toNNReal o : Measure ℝ) = Paths.densityMeasure z →
      ∀ I : Set ℝ, IsOpen I → (frontier {y | (z y : ℝ) = 0} ∩ I).Nonempty →
        dimH (frontier {y | (z y : ℝ) = 0} ∩ I) = ENNReal.ofReal (1 - 2 * ρ) := by
  exact fixedFromHeat (γ := γ) path mΦ dom ht hr hr' he hb hb' ratio low step half cov
    drift hm hB hq (meanOfFirst path mass first v) power geometry

end CriticalGeometry
