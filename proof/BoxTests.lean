import BoxPairs

/- Convert the conditional pair bound to the finite test moments
in the original physical coordinates. -/
open MeasureTheory Set Filter Unified SheTheorem
open scoped Topology NNReal ENNReal CompactlySupported
namespace CriticalGeometry

noncomputable def testCut (g : C_c(ℝ, ℝ)) : Prop :=
  (∀ y, 0 ≤ g y ∧ g y ≤ 1) ∧ (∀ y ∈ Icc (-1/2:ℝ) (1/2), g y = 1) ∧
    ∀ y ∉ Icc (-1:ℝ) 1, g y = 0

theorem testCutExists : ∃ g : C_c(ℝ, ℝ), testCut g := by
  obtain ⟨g,cg,p,b,z⟩ := cutoffExists (-1/2) (1/2) (l := -1) (r := 1) (by norm_num) (by norm_num)
  let f : C_c(ℝ, ℝ) := ⟨⟨fun x => g x,NNReal.continuous_coe.comp cg⟩,
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1:ℝ)) (b := 1))
      (fun x h => by
        by_contra hx
        exact (Function.mem_support.mp h) (by simp [z x hx]))⟩
  exact ⟨f,fun y => ⟨(g y).coe_nonneg,by exact_mod_cast b y⟩,
    fun y hy => by simp [f,p y hy],fun y hy => by simp [f,z y hy]⟩

noncomputable def kernelCost (C ρ : ℝ) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (C * (1 + |z.1-z.2| ^ (-(2*ρ)))) ∂compactSquare (-1) 1

theorem kernelCostFinite {C ρ : ℝ} (hc : 0 ≤ C) (hr : 0 < ρ) (hr' : ρ < 1/2) :
    kernelCost C ρ < ∞ := by
  simpa [kernelCost] using finiteMajorant (-1) 1 (s := 0) hr hc (by linarith)

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {α γ β k ρ T A C c M s x y z v : ℝ} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    {u : Paths.Field Ω} {Φ H : FiniteMeasure ℝ → ℝ} {E : Set Ω}
    {g : C_c(ℝ, ℝ)} {f : Ω → ℝ → ℝ}

theorem energyOnEvent [IsFiniteMeasure P] {D : Ω → ℝ → ℝ≥0∞}
    (mD : Measurable (fun p : Ω × ℝ => D p.1 p.2)) (hc : 0 ≤ C) (hr : 0 < ρ)
    (h : ∀ y ∈ Icc (-1:ℝ) 1, ∀ z ∈ Icc (-1:ℝ) 1, y ≠ z →
      (∫⁻ w in E, D w y * D w z ∂P) ≤
        ENNReal.ofReal (P.real E*C*(min (max v (|y-z|^2)) 1)^(-ρ))) :
    (∫⁻ w in E, approxEnergy (-1) 1 0 D w ∂P) ≤ ENNReal.ofReal (P.real E) * kernelCost C ρ := by
  have : IsFiniteMeasure (compactSquare (-1) 1) := by unfold compactSquare; infer_instance
  unfold approxEnergy kernelCost
  rw [lintegral_lintegral_swap (energyIntegrandMeas 0 mD).aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [squareOffDiagonal (-1) 1] with p hp
  have z := twoCentreKernel (s := 0) (h := v) (abs_pos.mpr (sub_ne_zero.mpr hp.2.2)) hr hc
  simp only [neg_zero,Real.rpow_zero,one_mul,zero_add] at z
  simp only [ENNReal.rpow_zero,inv_one,one_mul]
  rw [← ENNReal.ofReal_mul measureReal_nonneg]
  refine (h _ hp.1 _ hp.2.1 hp.2.2).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left z measureReal_nonneg

theorem testMassBound (cg : testCut g) (mf : Measurable fun p : Ω × ℝ => f p.1 p.2)
    (nn : ∀ w y, 0 ≤ f w y) (w : Ω) :
    ENNReal.ofReal (testPair g f w) ≤
      volume.withDensity (fun y => ENNReal.ofReal (f w y)) (Icc (-1:ℝ) 1) := by
  have mw : Measurable (f w) := mf.comp (measurable_const.prodMk measurable_id)
  rw [testPair,integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun y => mul_nonneg (cg.1 y).1 (nn w y))
    (g.continuous.measurable.mul mw).aestronglyMeasurable,withDensity_apply _ measurableSet_Icc,
    ← lintegral_indicator measurableSet_Icc]
  refine ENNReal.ofReal_toReal_le.trans (lintegral_mono fun y => ?_)
  by_cases hy : y ∈ Icc (-1:ℝ) 1
  · rw [indicator_of_mem hy]
    exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (nn w y) (cg.1 y).2)
  · simp [hy,cg.2.2 y hy]

theorem testSquareOnEvent [IsFiniteMeasure P] (cg : testCut g)
    (mf : Measurable fun p : Ω × ℝ => f p.1 p.2) (nn : ∀ w y, 0 ≤ f w y)
    (hc : 0 ≤ C) (hr : 0 < ρ) (hr' : ρ < 1/2)
    (h : ∀ y ∈ Icc (-1:ℝ) 1, ∀ z ∈ Icc (-1:ℝ) 1, y ≠ z →
      (∫⁻ w in E, ENNReal.ofReal (f w y) * ENNReal.ofReal (f w z) ∂P) ≤
        ENNReal.ofReal (P.real E*C*(min (max v (|y-z|^2)) 1)^(-ρ))) :
    IntegrableOn (fun w => testPair g f w ^ 2) E P ∧
      (∫ w in E, testPair g f w ^ 2 ∂P) ≤ (kernelCost C ρ).toReal * P.real E := by
  have b := energyOnEvent (D := fun w y => ENNReal.ofReal (f w y)) mf.ennreal_ofReal hc hr h
  have k := kernelCostFinite hc hr hr'
  have a : (∫⁻ w in E, ENNReal.ofReal (testPair g f w ^ 2) ∂P) ≤
      ENNReal.ofReal (P.real E) * kernelCost C ρ := by
    refine le_trans (lintegral_mono fun w => ?_) b
    have p : 0 ≤ testPair g f w := integral_nonneg fun y => mul_nonneg (cg.1 y).1 (nn w y)
    rw [sq,ENNReal.ofReal_mul p,massSquare (D := fun w y => ENNReal.ofReal (f w y))
      mf.ennreal_ofReal]
    exact mul_le_mul' (testMassBound cg mf nn w) (testMassBound cg mf nn w)
  have top := ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := P.real E)) k
  have p : 0 ≤ᵐ[P.restrict E] (fun w => testPair g f w ^ 2) := ae_of_all _ fun _ => sq_nonneg _
  have i : IntegrableOn (fun w => testPair g f w ^ 2) E P :=
    ⟨((testPairMeas g mf).measurable.pow_const _).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal p).mpr (a.trans_lt top)⟩
  refine ⟨i,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae p i.aestronglyMeasurable]
  refine ((ENNReal.toReal_le_toReal (a.trans_lt top).ne top.ne).mpr a).trans_eq ?_
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal measureReal_nonneg,mul_comm]


variable [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
theorem unitIntegrable (path : Paths.PathData P F α μ X u)
    (mΦ : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (q : uniformPower P X k ρ T 128 (1/4) A) (hs : 0 < s) (st : s ≤ T)
    (hv : 0 < v) (le : v ≤ 1/4) (x y : ℝ) :
    Integrable (fun w => unitField Φ X k ρ T s x v w y) P ∧
      (∫ w, unitField Φ X k ρ T s x v w y ∂P) ≤ A*s^ρ := by
  have d := smallScale hs st hv le
  let z := boxPoint x s y
  obtain ⟨i,b⟩ := q _ z d.1 (by linarith [d.2.1])
  have j := i.mono' (observationMeas path mΦ (s*v) k T z).aestronglyMeasurable
    (ae_of_all _ fun w => by
      rw [Real.norm_of_nonneg (show 0 ≤ atZoom Φ X k (s*v) T z w from (dom _).1)]
      exact (dom _).2)
  refine ⟨j.const_mul (v^(-ρ)),?_⟩
  unfold unitField
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left ((integral_mono j i (fun _ => (dom _).2)).trans b)
    (Real.rpow_nonneg hv.le _)).trans_eq ?_
  rw [Real.mul_rpow hs.le hv.le,Real.rpow_neg hv.le]
  have p := Real.rpow_pos_of_pos hv ρ
  field_simp

theorem testLowerOnEvent (cg : testCut g) (mf : Measurable fun p : Ω × ℝ => f p.1 p.2)
    (nn : ∀ w y, 0 ≤ f w y) (i : ∀ y, Integrable (fun w => f w y) P)
    (b : ∀ y, (∫ w, f w y ∂P) ≤ A)
    (lower : ∀ y ∈ Icc (-1/2:ℝ) (1/2), c*P.real E ≤ (∫ w in E, f w y ∂P)) :
    c*P.real E ≤ (∫ w in E, testPair g f w ∂P) := by
  have j := (spatialBounds g mf nn i (fun y _ => b y)).1
  have js := j.mono_measure (Measure.prod_mono (Measure.restrict_le_self (s := E)) le_rfl)
  unfold testPair
  rw [integral_integral_swap (f := fun w y => g y * f w y) js]
  have a : ∀ y ∈ Icc (-1/2:ℝ) (1/2), c*P.real E ≤ ∫ w in E, g y * f w y ∂P := by
    intro y hy
    simp_rw [cg.2.1 y hy,one_mul]
    exact lower y hy
  have z := setIntegral_ge_of_const_le measurableSet_Icc isCompact_Icc.measure_lt_top.ne a
    js.integral_prod_right.integrableOn
  rw [Real.volume_real_Icc,show max ((1:ℝ)/2 - -1/2) 0 = 1 by norm_num,one_smul] at z
  exact z.trans (setIntegral_le_integral js.integral_prod_right
    (ae_of_all _ fun y => integral_nonneg fun w => mul_nonneg (cg.1 y).1 (nn w y)))

omit [IsProbabilityMeasure P] in
theorem physicalCut (cg : testCut g) (hs : 0 < s) (x c ρ : ℝ) :
    ∃ G : C_c(ℝ, ℝ), (∀ y ∉ Icc (x-Real.sqrt s) (x+Real.sqrt s), G y = 0) ∧
      ∀ z, G (boxPoint x s z) = (c * s^ρ / Real.sqrt s) * g z := by
  let d := Real.sqrt s
  have p : 0 < d := Real.sqrt_pos.mpr hs
  let f (y : ℝ) := (c * s^ρ / d) * g ((y-x)/d)
  have z (y : ℝ) (hy : y ∉ Icc (x-d) (x+d)) : f y = 0 := by
    have no : (y-x)/d ∉ Icc (-1:ℝ) 1 := by
      rintro ⟨a,b⟩
      exact hy ⟨by linarith [(le_div_iff₀ p).mp a],by linarith [(div_le_iff₀ p).mp b]⟩
    unfold f
    rw [cg.2.2 _ no,mul_zero]
  have cp := HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := x-d) (b := x+d)) (f := f)
    (fun y h => by_contra fun hy => (Function.mem_support.mp h) (z y hy))
  refine ⟨⟨⟨f,by unfold f; fun_prop⟩,cp⟩,z,fun y => ?_⟩
  change f (x+d*y) = _
  unfold f
  rw [add_sub_cancel_left,mul_div_cancel_left₀ _ p.ne']

omit m in
theorem testChange (G : C_c(ℝ, ℝ)) (hs : 0 < s) (hv : 0 < v)
    (cut : ∀ z, G (boxPoint x s z) = (c*s^ρ/Real.sqrt s) * g z)
    (n : ℕ) (sc : halfScale T n = s*v) (w : Ω) :
    testPair G (dyadicField Φ X k ρ T n) w =
      c * testPair g (unitField Φ X k ρ T s x v) w := by
  let d := Real.sqrt s
  have pd : 0 < d := Real.sqrt_pos.mpr hs
  let h (y : ℝ) := G y * dyadicField Φ X k ρ T n w y
  have eq : (∫ z, h (boxPoint x s z)) = d⁻¹ * (∫ y, h y) := by
    unfold boxPoint
    rw [Measure.integral_comp_mul_left (fun y => h (x+y)) d,integral_add_left_eq_self,
      smul_eq_mul,abs_of_pos (inv_pos.mpr pd)]
  change (∫ y, h y) = _
  apply mul_left_cancel₀ (inv_ne_zero pd.ne')
  rw [← eq,testPair,← integral_const_mul c,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only [h,dyadicField,unitField]
  rw [cut,sc,Real.mul_rpow hs.le hv.le,Real.rpow_neg hs.le]
  have p := Real.rpow_pos_of_pos hs ρ
  unfold d
  field_simp


/-- One first-moment lower bound at a single dyadic cut, followed by
uniform estimates on three one-centre weights. Both refer to the same
past event, tested without conditional probability kernels. -/
noncomputable def boxEstimates (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (Φ : FiniteMeasure ℝ → ℝ) (X : Paths.Process Ω) (k ρ T β M c A : ℝ) : Prop :=
  ∀ j x, let s := T*β^j
    ∃ n : ℕ, halfScale T n / s ≤ 1/4 ∧
      ∀ E, MeasurableSet[F (T-s).toNNReal] E → E ⊆ markedBox X k T β M x j →
        (∀ y ∈ Icc (-1/2:ℝ) (1/2), c*P.real E ≤
          ∫ w in E, unitField Φ X k ρ T s x (halfScale T n / s) w y ∂P) ∧
        localProfile P E X k ρ T s x A

theorem boxToTest (path : Paths.PathData P F α μ X u)
    (mΦ : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    {ht : 0 < T} {hb : 0 < β} {hb' : β < 1} (hr : 0 < ρ) (hr' : ρ < 1/2)
    (q : uniformPower P X k ρ T 128 (1/4) M)
    {L : ℝ} (hc : 0 < c) (est : boxEstimates P F Φ X k ρ T β L c A)
    (pc : 0 ≤ C) (two : unitTwo P Φ X k ρ T A C F)
    (cg : testCut g) (j : ℕ) (x : ℝ) {O : Set ℝ}
    (inside : Icc (x-Real.sqrt (T*β^j)) (x+Real.sqrt (T*β^j)) ⊆ O) :
    localMoments P (preterminal F ht hb hb') j (markedBox X k T β L x j)
      O (1 + (c⁻¹)^2 * (kernelCost C ρ).toReal) (dyadicField Φ X k ρ T) (dyadicInfo F ht) := by
  let s := T*β^j
  have hs : 0 < s := by unfold s; positivity
  have st : s ≤ T := mul_le_of_le_one_right ht.le (pow_le_one₀ hb.le hb'.le)
  obtain ⟨G,off,hg⟩ := physicalCut cg hs x c⁻¹ ρ
  obtain ⟨n,le,h⟩ := est j x
  let v (r) := halfScale T r / s
  have vp (r) : 0 < v r := div_pos (halfScaleRange ht r).1 hs
  have eq (r) : halfScale T r = s*v r := (mul_div_cancel₀ _ hs.ne').symm
  have nv : v n ≤ 1/4 := le
  have past : preterminal F ht hb hb' j ≤ dyadicInfo F ht n := by
    have b := (smallScale hs st (vp n) nv).2.2
    rw [← eq] at b
    exact F.mono (Real.toNNReal_mono b)
  refine ⟨markedMeas path ht hb hb' k L x j,G,n,fun y hy => off y (fun h => hy (inside h)),
    past,fun S ms sub => ?_⟩
  obtain ⟨first,pr⟩ := h S ms sub
  have m (r) := unitFieldMeas path mΦ k ρ T s x (v r)
  have nn (r) := unitFieldNonneg dom (vp r) X k ρ T s x
  have changeG (r w) : testPair G (dyadicField Φ X k ρ T r) w =
      c⁻¹ * testPair g (unitField Φ X k ρ T s x (v r)) w :=
    testChange G hs (vp r) hg r (eq r) w
  constructor
  · have b := unitIntegrable path mΦ dom q hs st (vp n) nv x
    have lower := testLowerOnEvent cg (m n) (nn n) (fun y => (b y).1) (fun y => (b y).2) first
    simp_rw [changeG,integral_const_mul]
    exact (le_inv_mul_iff₀ hc).mpr lower
  · filter_upwards [eventually_ge_atTop n] with r nr
    have vr := (div_le_div_of_nonneg_right (halfAnti ht nr) hs.le).trans nv
    have pair := two s x hs st S ms pr (v r) (vp r) vr
    obtain ⟨i,u⟩ := testSquareOnEvent cg (m r) (nn r) pc hr hr' pair
    simp_rw [changeG,mul_pow]
    refine ⟨i.const_mul _,?_⟩
    rw [integral_const_mul,add_mul,one_mul,mul_assoc]
    exact (mul_le_mul_of_nonneg_left u (sq_nonneg _)).trans
      (le_add_of_nonneg_left measureReal_nonneg)


theorem interiorFromOneCentre (path : Paths.PathData P F α μ X u)
    (mΦ : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    {ht : 0 < T} {hb : 0 < β} {hb' : β < 1} (hr : 0 < ρ) (hr' : ρ < 1/2)
    (pr : powerLaws P μ X k ρ T) (half : halfInput P F Φ X k ρ T)
    (cov : covarianceInput P F Φ X k T)
    (hc : 0 < c) (ha : 0 ≤ A) (est : boxEstimates P F Φ X k ρ T β M c A)
    {a b d e : ℝ} (ab : a < b) (de : d < e) :
    interiorTests P F Φ X k ρ ht hb hb' M (Ioo a e) b d := by
  obtain ⟨_,_,q⟩ := powerUniform ht (by norm_num) (by norm_num) pr.1
  obtain ⟨C,pc,two⟩ := unitTwoFromCovariance path mΦ dom hr (by linarith)
    (fourToProfiles (powersToFour ht pr)).1 half cov ha
  obtain ⟨g,cg⟩ := testCutExists
  have lim : Tendsto (fun j : ℕ => Real.sqrt (T*β^j)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hb.le hb').const_mul T).sqrt
  refine ⟨1 + (c⁻¹)^2 * (kernelCost C ρ).toReal,by positivity,?_⟩
  filter_upwards [lim.eventually (gt_mem_nhds (sub_pos.mpr ab)),
    lim.eventually (gt_mem_nhds (sub_pos.mpr de))] with j l r
  intro x hx
  refine boxToTest path mΦ dom hr hr' q hc est pc two cg j x ?_
  rintro y ⟨yl,yr⟩
  exact ⟨by linarith [hx.1],by linarith [hx.2]⟩

/-- Both uses of the two-centre estimate now follow from one-step
covariance and one-centre inputs. All tests use the original process,
time, deterministic measure, scaling exponent and filtration. -/
theorem fixedFromOneCentre (path : Paths.PathData P F α μ X u) (mΦ : Measurable Φ)
    (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν) (ht : 0 < T)
    (hr : 0 < ρ) (hr' : ρ < 1/2) (he : hitEstimates H C) (hb : 0 < β) (hb' : β < 1)
    (pr : powerLaws P μ X (SHEClosed.Joint.scaling α γ) ρ T)
    (half : halfInput P F Φ X (SHEClosed.Joint.scaling α γ) ρ T)
    (cov : covarianceInput P F Φ X (SHEClosed.Joint.scaling α γ) T)
    (drift : driftInput P F X (SHEClosed.Joint.scaling α γ) T β M)
    (hc : 0 < c) (ha : 0 ≤ A)
    (est : boxEstimates P F Φ X (SHEClosed.Joint.scaling α γ) ρ T β M c A)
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
  refine fixedFromDrift (γ := γ) path mΦ dom ht hr hr' he hb hb' pr half cov drift ?_ geometry
  intro a b d e ab _ de
  exact interiorFromOneCentre path mΦ dom hr hr' pr half cov hc ha est ab de

end CriticalGeometry
