import MissControl

/- Apply the single-centre spectral bounds at a fixed physical terminal time.
The scaling law for conditional hits and the spectral estimates remain explicit. -/
open MeasureTheory Set Filter Unified SheTheorem
open scoped Topology NNReal ENNReal
namespace CriticalGeometry

noncomputable def startBound (μ : FiniteMeasure ℝ) (k T D p : ℝ) :=
  ((T^(-k-1/2) * (μ : Measure ℝ).real univ) * heatKernel D 0)^p

theorem startPowerBound (μ : FiniteMeasure ℝ) (k x : ℝ) {T D p : ℝ}
    (ht : 0 < T) (hd : 0 < D) (hp : 0 ≤ p) :
    powerWeight D p (zoomState μ T k x) ≤ startBound μ k T D p := by
  let ν := zoomState μ T k x
  have b := integral_mono_of_nonneg (μ := (ν : Measure ℝ))
    (f := heatKernel D) (ae_of_all _ fun y => heatKernel_nonneg _ _)
    (integrable_const (heatKernel D 0)) (ae_of_all _ fun y => heatKernel_le_at_zero hd y)
  have m : (ν : Measure ℝ).real univ = T ^ (-k-1/2) * (μ : Measure ℝ).real univ := by
    change (zoomLaw μ T k x univ).toReal = _
    rw [zoomLaw,smul_apply,smul_eq_mul,Measure.map_apply (by fun_prop) MeasurableSet.univ,
      preimage_univ,ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.rpow_nonneg ht.le _)]
    rfl
  rw [integral_const,smul_eq_mul,m] at b
  have a : (1+heatMoment ν 1)^(-8:ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (heatMomentNonneg _ _)) (by norm_num)
  exact (mul_le_of_le_one_right (Real.rpow_nonneg (heatMomentNonneg ν D) p) a).trans
    (Real.rpow_le_rpow (heatMomentNonneg _ _) b hp)

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {α γ k ρ T D p C l r a b x h : ℝ} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    {u : Paths.Field Ω} {Φ H : FiniteMeasure ℝ → ℝ} {Γ : Ω → Set ℝ}

noncomputable def powerLaw (P : Measure Ω) (μ : FiniteMeasure ℝ) (X : Paths.Process Ω)
    (k ρ T D p : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ h x : ℝ, 0 < h → h ≤ T →
    Integrable (atZoom (powerWeight D p) X k h T x) P ∧
    (∫ w, atZoom (powerWeight D p) X k h T x w ∂P) ≤ C * (h/T)^ρ *
      (wide 128 (zoomState μ T k x) + powerWeight D p (zoomState μ T k x))

noncomputable def powerLaws (P : Measure Ω) (μ : FiniteMeasure ℝ) (X : Paths.Process Ω)
    (k ρ T : ℝ) : Prop :=
  powerLaw P μ X k ρ T 128 (1/4) ∧ powerLaw P μ X k ρ T 128 (1/2) ∧
  powerLaw P μ X k ρ T 256 (1/4) ∧ powerLaw P μ X k ρ T 256 (3/4) ∧
  powerLaw P μ X k ρ T 256 (254/1020)

noncomputable def uniformPower (P : Measure Ω) (X : Paths.Process Ω) (k ρ T D p C : ℝ) : Prop :=
  ∀ h x : ℝ, 0 < h → h ≤ T →
    Integrable (atZoom (powerWeight D p) X k h T x) P ∧
    (∫ w, atZoom (powerWeight D p) X k h T x w ∂P) ≤ C * h^ρ

theorem powerUniform (ht : 0 < T) (hd : 0 < D) (hp : 0 ≤ p) (law : powerLaw P μ X k ρ T D p) :
    ∃ C : ℝ, 0 ≤ C ∧ uniformPower P X k ρ T D p C := by
  obtain ⟨A,ha,law⟩ := law
  let R := startBound μ k T 128 (1/4) + startBound μ k T D p
  have nonneg (d e : ℝ) : 0 ≤ startBound μ k T d e :=
    Real.rpow_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) measureReal_nonneg)
      (heatKernel_nonneg _ _)) _
  have nr : 0 ≤ R := add_nonneg (nonneg _ _) (nonneg _ _)
  refine ⟨A * R / T^ρ,by positivity,fun h x hh le => ?_⟩
  obtain ⟨i,q⟩ := law h x hh le
  have b : wide 128 (zoomState μ T k x) ≤ startBound μ k T 128 (1/4) :=
    startPowerBound μ k x ht (by norm_num) (by norm_num)
  refine ⟨i,q.trans ((mul_le_mul_of_nonneg_left
    (add_le_add b (startPowerBound μ k x ht hd hp)) (by positivity)).trans_eq ?_)⟩
  rw [Real.div_rpow hh.le ht.le]
  unfold R
  ring

theorem powerMoment (ht : 0 < T) (hd : 0 < D) (hp : 0 ≤ p) (law : powerLaw P μ X k ρ T D p) :
    spectralMoment P X k ρ T (powerWeight D p) := by
  obtain ⟨A,ha,q⟩ := powerUniform ht hd hp law
  exact fun _ _ => ⟨A,ha,fun h hh le x _ => q h x hh le⟩

theorem powersToFour (ht : 0 < T) (law : powerLaws P μ X k ρ T) : fourMoments P X k ρ T := by
  obtain ⟨_,a,b,c,d⟩ := law
  exact ⟨powerMoment ht (by norm_num) (by norm_num) a,powerMoment ht (by norm_num) (by norm_num) b,
    powerMoment ht (by norm_num) (by norm_num) c,powerMoment ht (by norm_num) (by norm_num) d⟩

noncomputable def ballHit (Γ : Ω → Set ℝ) (x r : ℝ) :=
  {w | (Γ w ∩ Ioo (x-r) (x+r)).Nonempty}

noncomputable def hitEstimates (H : FiniteMeasure ℝ → ℝ) (C : ℝ) : Prop :=
  0 ≤ C ∧ (∀ ν, H ν ≤ C * wide 128 ν) ∧
    ∀ L : ℝ, 0 < L → ∃ δ : ℝ, 0 < δ ∧ ∀ ν, hitBox L ν → δ ≤ H ν

noncomputable def hitLaw (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (H : FiniteMeasure ℝ → ℝ) (X : Paths.Process Ω) (k : ℝ) {T : ℝ} (ht : 0 < T)
    (Γ : Ω → Set ℝ) : Prop :=
  (∀ x r : ℝ, 0 < r → AEStronglyMeasurable[⨆ n, dyadicInfo F ht n]
    ((ballHit Γ x r).indicator (fun _ => (1:ℝ))) P) ∧
  ∀ s x : ℝ, 0 < s → s ≤ T →
    P[(ballHit Γ x (Real.sqrt s)).indicator (fun _ => (1:ℝ)) | F (T-s).toNNReal] =ᵐ[P]
      atZoom H X k s T x

variable [IsProbabilityMeasure P]

theorem hitIntegrable {G : Filtration ℕ m} {E : Set Ω}
    (pre : AEStronglyMeasurable[⨆ n, G n] (E.indicator (fun _ => (1:ℝ))) P) :
    Integrable (E.indicator (fun _ => (1:ℝ))) P :=
  (integrable_const (1:ℝ)).mono' (pre.mono (iSup_le G.le))
    (ae_of_all _ fun w => by by_cases h : w ∈ E <;> simp [h])

omit [IsProbabilityMeasure P] in
theorem hitIntegral {E : Set Ω} (i : Integrable (E.indicator (fun _ => (1:ℝ))) P) :
    (∫ w, E.indicator (fun _ => (1:ℝ)) w ∂P) = P.real E := by
  have null : NullMeasurableSet E P := by
    rw [show E = (E.indicator (fun _ => (1:ℝ))) ⁻¹' {1} by
      ext w; by_cases h : w ∈ E <;> simp [h]]
    exact i.aemeasurable.nullMeasurable (measurableSet_singleton _)
  rw [integral_indicator₀ null,setIntegral_const,smul_eq_mul,mul_one]

theorem hitUpper {A : ℝ} {ht : 0 < T}
    (q : uniformPower P X k ρ T 128 (1/4) A) (he : hitEstimates H C)
    (law : hitLaw P F H X k ht Γ) (x r : ℝ) (hr : 0 < r) (le : r ≤ Real.sqrt T) :
    P.real (ballHit Γ x r) ≤ (C*A) * r^(2*ρ) := by
  have i := hitIntegrable (G := dyadicInfo F ht) (law.1 x r hr)
  have h : r^2 ≤ T := (pow_le_pow_left₀ hr.le le 2).trans_eq (Real.sq_sqrt ht.le)
  have p := law.2 (r^2) x (by positivity) h
  rw [Real.sqrt_sq hr.le] at p
  obtain ⟨j,b⟩ := q (r^2) x (by positivity) h
  rw [← hitIntegral i,← integral_condExp (F.le (T-r^2).toNNReal)]
  refine (integral_mono_ae integrable_condExp (j.const_mul C)
    (p.mono fun w hw => hw.trans_le (he.2.1 _))).trans ?_
  rw [integral_const_mul,Real.rpow_mul hr.le,Real.rpow_two,mul_assoc]
  exact mul_le_mul_of_nonneg_left b he.1


theorem sqrtHalfZero (T : ℝ) :
    Tendsto (fun n => Real.sqrt (halfScale T n)) atTop (𝓝 0) := by
  have z := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul (T/2)
  rw [mul_zero] at z
  have h : Tendsto (halfScale T) atTop (𝓝 0) := z.congr (fun n => by
    unfold halfScale
    rw [pow_succ,div_pow,one_pow]
    ring)
  simpa using h.sqrt

theorem rationalHitInput {ht : 0 < T} (he : hitEstimates H C)
    (law : hitLaw P F H X k ht Γ) (al : a < l) (lr : l < r) (rb : r < b) :
    boxHitInput P F X k ht {w | (Γ w ∩ Ioo a b).Nonempty} l r := by
  let E := {w | (Γ w ∩ Ioo a b).Nonempty}
  have eq : E = ballHit Γ ((a+b)/2) ((b-a)/2) := by
    simp [ballHit,E,show (a+b)/2-(b-a)/2 = a by ring,show (a+b)/2+(b-a)/2 = b by ring]
  have pre : AEStronglyMeasurable[⨆ n, dyadicInfo F ht n] (E.indicator (fun _ => (1:ℝ))) P := by
    rw [eq]
    exact law.1 _ _ (by linarith)
  refine ⟨pre,fun L pl => ?_⟩
  obtain ⟨δ,pδ,hδ⟩ := he.2.2 L pl
  refine ⟨δ,pδ,?_⟩
  filter_upwards [(sqrtHalfZero T).eventually (gt_mem_nhds (sub_pos.mpr al)),
    (sqrtHalfZero T).eventually (gt_mem_nhds (sub_pos.mpr rb))] with n ha hb
  intro x hx
  let d := halfScale T n
  have pd : 0 < d := (halfScaleRange ht n).1
  have le : d ≤ T := by unfold d; linarith [(halfScaleRange ht n).2]
  have sub : ballHit Γ x (Real.sqrt d) ⊆ E := by
    rintro w ⟨y,hy,h1,h2⟩
    change Real.sqrt d < l-a at ha
    change Real.sqrt d < b-r at hb
    exact ⟨y,hy,by linarith [hx.1],by linarith [hx.2]⟩
  have bd := condExp_mono (m := F (T-d).toNNReal)
    (hitIntegrable (G := dyadicInfo F ht) (law.1 x (Real.sqrt d) (by positivity)))
    (hitIntegrable (G := dyadicInfo F ht) pre)
    (ae_of_all _ (indicator_le_indicator_of_subset sub (fun _ => zero_le_one)))
  filter_upwards [law.2 d x pd le,bd] with w e h box
  exact (hδ _ box).trans (e.symm.trans_le h)

theorem tailByHit (path : Paths.PathData P F α μ X u) (mΦ : Measurable Φ)
    (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν) {ht : 0 < T}
    (he : hitEstimates H C) (law : hitLaw P F H X k ht Γ)
    (pr : spectralMoment P X k ρ T missWeight) (al : a < l) (lr : l < r) (rb : r < b) :
    tailInput P (boundarySequence Φ X k ρ T) {w | Γ w ∩ Ioo a b = ∅} l r := by
  obtain ⟨s,as',sl⟩ := exists_between al
  obtain ⟨t,rt,tb⟩ := exists_between rb
  have h := rationalHitInput he law as' (sl.trans (lr.trans rt)) tb
  have b := tailFromBoxes path mΦ dom ht sl rt pr h
  simpa only [compl_ofPred,not_nonempty_iff_eq_empty] using b

/-- One scaled conditional hit function provides the upper dimension estimate
and the exclusion of mass on a miss. Its law, the preterminal hit event
and the lower-direction finite tests are explicit premises. -/
theorem fixedFromHitLaw (path : Paths.PathData P F α μ X u) (mΦ : Measurable Φ)
    (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν) (ht : 0 < T)
    {β : ℝ} (hr : 0 < ρ) (hr' : ρ < 1/2) (he : hitEstimates H C) (hb : 0 < β) (hb' : β < 1)
    (pr : powerLaws P μ X (SHEClosed.Joint.scaling α γ) ρ T)
    (half : halfInput P F Φ X (SHEClosed.Joint.scaling α γ) ρ T)
    (cov : covarianceInput P F Φ X (SHEClosed.Joint.scaling α γ) T)
    (geometry : ∀ v : Ω → ℝ → ℝ≥0,
      Measurable (fun z : Ω × ℝ => v z.1 z.2) → (∀ o, Continuous (v o)) →
      (∀ᵐ o ∂P, (X T.toNNReal o : Measure ℝ) = Paths.densityMeasure (v o)) →
      hitLaw P F H X (SHEClosed.Joint.scaling α γ) ht
        (fun w => frontier {y | (v w y : ℝ) = 0}) ∧
      (∀ a b c d : ℚ, (a:ℝ) < b → (b:ℝ) < c → (c:ℝ) < d →
        testVisits P (preterminal F ht hb hb')
          {o | (frontier {y | (v o y : ℝ) = 0} ∩ Icc (b:ℝ) c).Nonempty}
          (Ioo (a:ℝ) d) (dyadicField Φ X (SHEClosed.Joint.scaling α γ) ρ T) (dyadicInfo F ht))) :
    ∀ᵐ o ∂P, (∃ z : ℝ → ℝ≥0, Continuous z ∧
      (X T.toNNReal o : Measure ℝ) = Paths.densityMeasure z) ∧
      ∀ z : ℝ → ℝ≥0, Continuous z →
      (X T.toNNReal o : Measure ℝ) = Paths.densityMeasure z →
      ∀ I : Set ℝ, IsOpen I → (frontier {y | (z y : ℝ) = 0} ∩ I).Nonempty →
        dimH (frontier {y | (z y : ℝ) = 0} ∩ I) = ENNReal.ofReal (1 - 2 * ρ) := by
  obtain ⟨A,ha,q⟩ := powerUniform ht (by norm_num) (by norm_num) pr.1
  obtain ⟨p,m⟩ := fourToProfiles (powersToFour ht pr)
  refine fixedFromCovariance (γ := γ) path mΦ dom ht hr hr' (mul_nonneg he.1 ha)
    hb hb' p half cov ?_
  intro v mv cv eq
  obtain ⟨law,vis⟩ := geometry v mv cv eq
  exact ⟨hitUpper q he law,fun a b c d ab bc cd =>
    ⟨vis a b c d ab bc cd,tailByHit path mΦ dom he law m ab bc cd⟩⟩

end CriticalGeometry
