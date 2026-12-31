import BoxTests

/- A positive first cut from raw heat moments. The interpolation uses
a q-th moment strictly above one, available in both index ranges. -/
open MeasureTheory Set Filter Unified SheTheorem
open scoped Topology NNReal ENNReal
namespace CriticalGeometry

noncomputable def positiveBoxes (Φ : FiniteMeasure ℝ → ℝ) : Prop :=
  ∀ L : ℝ, 0 < L → ∃ δ : ℝ, 0 < δ ∧ ∀ ν, hitBox L ν → δ ≤ Φ ν

theorem cutoffNumbers {a B q : ℝ} (ha : 0 < a) (hb : 0 < B) (hq : 1 < q) :
    ∃ L R : ℝ, 0 < L ∧ 0 < R ∧ L⁻¹ + (R/L)*B + R^(1-q)*B = a/2 := by
  let R := (a/(4*B))^((1-q)⁻¹)
  let L := 4*(1+R*B)/a
  have pr : 0 < R := by unfold R; positivity
  have pl : 0 < L := by unfold L; positivity
  refine ⟨L,R,pl,pr,?_⟩
  have r : R^(1-q) = a/(4*B) :=
    Real.rpow_inv_rpow (by positivity) (sub_ne_zero.mpr hq.ne)
  rw [r]
  unfold L
  field_simp
  ring

theorem cutEnvelope {L R δ q : ℝ} {Φ : FiniteMeasure ℝ → ℝ}
    (pl : 0 < L) (pr : 0 < R) (pd : 0 < δ) (hq : 1 < q)
    (nn : ∀ ν, 0 ≤ Φ ν) (box : ∀ ν, hitBox L ν → δ ≤ Φ ν) (ν : FiniteMeasure ℝ) :
    heatMoment ν 1 ≤ L⁻¹ + (R/L)*heatMoment ν 128 + R^(1-q)*heatMoment ν 1^q +
      (R/δ)*Φ ν := by
  let Z := heatMoment ν 1
  let Y := heatMoment ν 128
  have pz : 0 ≤ Z := heatMomentNonneg _ _
  have py : 0 ≤ Y := heatMomentNonneg _ _
  have pf := nn ν
  change Z ≤ L⁻¹ + R/L*Y + R^(1-q)*Z^q + R/δ*Φ ν
  by_cases h : R ≤ Z
  · have t := Real.rpow_le_rpow_of_nonpos pr h (by linarith : 1-q ≤ 0)
    have a := mul_le_mul_of_nonneg_right t (by positivity : 0 ≤ Z^q)
    rw [← Real.rpow_add (pr.trans_le h),sub_add_cancel,Real.rpow_one] at a
    exact a.trans ((le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity)))
  have u := (not_le.mp h).le
  by_cases l : L⁻¹ ≤ Z
  · by_cases y : Y ≤ L
    · have b := mul_le_mul_of_nonneg_left (box ν ⟨l,y⟩) (by positivity : 0 ≤ R/δ)
      rw [div_mul_cancel₀ _ pd.ne'] at b
      exact (u.trans b).trans (le_add_of_nonneg_left (by positivity))
    have b := mul_le_mul_of_nonneg_left (le_of_not_ge y) (by positivity : 0 ≤ R/L)
    rw [div_mul_cancel₀ _ pl.ne'] at b
    exact (u.trans b).trans (((le_add_of_nonneg_left (by positivity)).trans
      (le_add_of_nonneg_right (by positivity))).trans (le_add_of_nonneg_right (by positivity)))
  exact ((not_le.mp l).le).trans (((le_add_of_nonneg_right (by positivity)).trans
    (le_add_of_nonneg_right (by positivity))).trans (le_add_of_nonneg_right (by positivity)))

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {α γ β k ρ T A B D p M a q s x y : ℝ} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    {u : Paths.Field Ω} {Φ H : FiniteMeasure ℝ → ℝ} {E : Set Ω}

noncomputable def cutHeat (P : Measure Ω) (E : Set Ω) (Y : Ω → FiniteMeasure ℝ)
    (a B q : ℝ) : Prop :=
  IntegrableOn (fun w => heatMoment (Y w) 1) E P ∧
  a * P.real E ≤ (∫ w in E, heatMoment (Y w) 1 ∂P) ∧
  IntegrableOn (fun w => heatMoment (Y w) 1 ^ q) E P ∧
  (∫ w in E, heatMoment (Y w) 1 ^ q ∂P) ≤ B * P.real E ∧
  (∀ D ∈ ({128,256} : Set ℝ), IntegrableOn (fun w => heatMoment (Y w) D) E P ∧
    (∫ w in E, heatMoment (Y w) D ∂P) ≤ B * P.real E)

noncomputable def quarterState (X : Paths.Process Ω) (k T s x y : ℝ) (w : Ω) :=
  zoomState (X (T-s*(1/4)).toNNReal w) (s*(1/4)) k (boxPoint x s y)

noncomputable def quarterInput (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (X : Paths.Process Ω) (k T β M a B q : ℝ) : Prop :=
  ∀ j x, let s := T*β^j
    ∀ y ∈ Icc (-1:ℝ) 1, ∀ E, MeasurableSet[F (T-s).toNNReal] E →
      E ⊆ markedBox X k T β M x j → cutHeat P E (quarterState X k T s x y) a B q

variable [IsProbabilityMeasure P]

theorem quarterPositive (P : Measure Ω) [IsProbabilityMeasure P] (ha : 0 < a)
    (hb : 0 < B) (hq : 1 < q) (nn : ∀ ν, 0 ≤ Φ ν) (lower : positiveBoxes Φ) :
    ∃ c : ℝ, 0 < c ∧ ∀ E Y, cutHeat P E Y a B q → IntegrableOn (fun w => Φ (Y w)) E P →
      c * P.real E ≤ ∫ w in E, Φ (Y w) ∂P := by
  obtain ⟨L,R,pl,pr,eq⟩ := cutoffNumbers ha hb hq
  obtain ⟨δ,pd,b⟩ := lower L pl
  refine ⟨(a/2)/(R/δ),by positivity,fun E Y est i => ?_⟩
  obtain ⟨iz,l,iq,r,bnd⟩ := est
  obtain ⟨iy,h⟩ := bnd 128 (by simp)
  have one : IntegrableOn (fun _ => L⁻¹) E P := (integrable_const _).integrableOn
  have u := iy.const_mul (R/L)
  have v := iq.const_mul (R^(1-q))
  have w := i.const_mul (R/δ)
  have e := integral_mono iz (((one.add u).add v).add w)
    (fun w => cutEnvelope pl pr pd hq nn b (Y w))
  rw [integral_add' ((one.add u).add v) w,integral_add' (one.add u) v,integral_add' one u,
    integral_const_mul,integral_const_mul,integral_const_mul,setIntegral_const,smul_eq_mul] at e
  rw [div_mul_eq_mul_div,div_le_iff₀' (by positivity : 0 < R/δ)]
  linarith [congrArg (fun t => t * P.real E) eq,
    mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ R/L),
    mul_le_mul_of_nonneg_left r (by positivity : 0 ≤ R^(1-q))]


/-- Only five instances of the wider-weight restart estimate are used.
The deterministic cut u can include the initial time T-u = 0. -/
noncomputable def powerStep (P : Measure Ω) (F : Filtration ℝ≥0 m) (X : Paths.Process Ω)
    (k ρ T D p A : ℝ) : Prop :=
  ∀ u h x : ℝ, 0 < h → h ≤ u → u ≤ T →
    Integrable (atZoom (powerWeight D p) X k h T x) P ∧
      ∀ᵐ w ∂P, P[atZoom (powerWeight D p) X k h T x | F (T-u).toNNReal] w ≤
        A * (h/u)^ρ * (atZoom (wide 128) X k u T x w + atZoom (powerWeight D p) X k u T x w)

noncomputable def powerSteps (P : Measure Ω) (F : Filtration ℝ≥0 m) (X : Paths.Process Ω)
    (k ρ T A : ℝ) : Prop :=
  0 ≤ A ∧ powerStep P F X k ρ T 128 (1/4) A ∧ powerStep P F X k ρ T 128 (1/2) A ∧
  powerStep P F X k ρ T 256 (1/4) A ∧ powerStep P F X k ρ T 256 (3/4) A ∧
  powerStep P F X k ρ T 256 (254/1020) A

theorem powerFromStart (path : Paths.PathData P F α μ X u)
    (ha : 0 ≤ A) (step : powerStep P F X k ρ T D p A) :
    powerLaw P μ X k ρ T D p := by
  refine ⟨A,ha,fun h x hh le => ?_⟩
  obtain ⟨i,b⟩ := step T h x hh le le_rfl
  refine ⟨i,?_⟩
  let C := A * (h/T)^ρ * (wide 128 (zoomState μ T k x) + powerWeight D p (zoomState μ T k x))
  have bound : P[atZoom (powerWeight D p) X k h T x | F (T-T).toNNReal] ≤ᵐ[P] fun _ => C := by
    filter_upwards [path.initial,b] with w hw hb
    refine hb.trans_eq ?_
    unfold atZoom C
    rw [sub_self,Real.toNNReal_zero,hw]
  have e := integral_mono_ae integrable_condExp (integrable_const _) bound
  rw [integral_condExp (F.le _),integral_const,probReal_univ,one_smul] at e
  exact e

theorem stepsToPowers (path : Paths.PathData P F α μ X u) (pr : powerSteps P F X k ρ T A) :
    powerLaws P μ X k ρ T := by
  obtain ⟨ha,a,b,c,d,e⟩ := pr
  exact ⟨powerFromStart path ha a,powerFromStart path ha b,powerFromStart path ha c,
    powerFromStart path ha d,powerFromStart path ha e⟩

omit [IsProbabilityMeasure P] in
theorem powerHeatBound (ν : FiniteMeasure ℝ) (D : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    powerWeight D p ν ≤ 1 + heatMoment ν D := by
  have a := heatMomentNonneg ν D
  have z := le_add_of_nonneg_right (a := (1:ℝ)) (heatMomentNonneg ν 1)
  have t := Real.rpow_le_one_of_one_le_of_nonpos z (by norm_num : (-8:ℝ) ≤ 0)
  exact (mul_le_of_le_one_right (Real.rpow_nonneg a p) t).trans
    ((Real.rpow_le_rpow a (le_add_of_nonneg_left zero_le_one) hp).trans
      (Real.rpow_le_self_of_one_le (le_add_of_nonneg_right a) hp'))

noncomputable def cutFactor (A B ρ : ℝ) := A * 4^ρ * (2+B+B)

theorem quarterPower (step : powerStep P F X k ρ T D p A) (ha : 0 ≤ A)
    (hd : D ∈ ({128,256} : Set ℝ)) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hs : 0 < s) (st : s ≤ T) (ms : MeasurableSet[F (T-s).toNNReal] E)
    (h : cutHeat P E (quarterState X k T s x y) a B q)
    {v : ℝ} (hv : 0 < v) (le : v ≤ 1/4) :
    Integrable (atZoom (powerWeight D p) X k (s*v) T (boxPoint x s y)) P ∧
    (∫ w in E, atZoom (powerWeight D p) X k (s*v) T (boxPoint x s y) w ∂P) ≤
      cutFactor A B ρ * P.real E * v^ρ := by
  let z := boxPoint x s y
  let R := s*(1/4)
  have r : 0 < R := by unfold R; positivity
  have b : R ≤ s := by unfold R; linarith
  let Y := quarterState X k T s x y
  let W (d : ℝ) (w : Ω) := heatMoment (Y w) d
  let J := A * (s*v/R)^ρ
  have j : 0 ≤ J := by unfold J; positivity
  obtain ⟨i,bd⟩ := step R (s*v) z (by positivity) (mul_le_mul_of_nonneg_left le hs.le) (b.trans st)
  obtain ⟨i₁,a₁⟩ := h.2.2.2.2 128 (by simp)
  obtain ⟨i₂,a₂⟩ := h.2.2.2.2 D hd
  have mR := F.mono (Real.toNNReal_mono (sub_le_sub_left b T)) _ ms
  let cost (w : Ω) := 2 + W 128 w + W D w
  have i₀ : IntegrableOn (fun _ => (2:ℝ)) E P := (integrable_const _).integrableOn
  have ic : IntegrableOn cost E P := (i₀.add i₁).add i₂
  have hcost : (∫ w in E, cost w ∂P) ≤ (2+B+B)*P.real E := by
    change (∫ w in E, 2 + W 128 w + W D w ∂P) ≤ _
    have l : IntegrableOn (W 128) E P := i₁
    have d : IntegrableOn (W D) E P := i₂
    erw [integral_add (i₀.add l) d,integral_add i₀ l,setIntegral_const,smul_eq_mul]
    unfold W Y
    linarith
  refine ⟨i,?_⟩
  rw [← setIntegral_condExp (F.le _) i mR]
  refine (integral_mono_ae integrable_condExp.integrableOn (ic.const_mul J) ?_).trans ?_
  · filter_upwards [ae_restrict_of_ae bd] with w hw
    refine hw.trans (mul_le_mul_of_nonneg_left (show wide 128 (Y w) + powerWeight D p (Y w) ≤
      cost w from ?_) j)
    have a : wide 128 (Y w) ≤ 1 + W 128 w := powerHeatBound (p := 1/4) _ _ (by norm_num) (by norm_num)
    have c : powerWeight D p (Y w) ≤ 1 + W D w := powerHeatBound _ _ hp hp'
    unfold cost
    linarith
  · rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hcost j).trans_eq ?_
    have eq : s*v/R = 4*v := by unfold R; field_simp
    unfold J cutFactor
    rw [eq,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hv.le]
    ring


theorem profileFromQuarter (step : powerSteps P F X k ρ T A)
    (hs : 0 < s) (st : s ≤ T) (ms : MeasurableSet[F (T-s).toNNReal] E)
    (h : ∀ y ∈ Icc (-1:ℝ) 1, cutHeat P E (quarterState X k T s x y) a B q) :
    localProfile P E X k ρ T s x (3 * cutFactor A B ρ) := by
  obtain ⟨ha,_,p₁,p₂,p₃,_⟩ := step
  intro y hy v hv le
  obtain ⟨i₁,b₁⟩ := quarterPower p₁ ha (by simp) (by norm_num) (by norm_num) hs st ms (h y hy) hv le
  obtain ⟨i₂,b₂⟩ := quarterPower p₂ ha (by simp) (by norm_num) (by norm_num) hs st ms (h y hy) hv le
  obtain ⟨i₃,b₃⟩ := quarterPower p₃ ha (by simp) (by norm_num) (by norm_num) hs st ms (h y hy) hv le
  refine (integral_add' i₁.integrableOn (i₂.add i₃).integrableOn).trans_le ?_
  rw [integral_add' i₂.integrableOn i₃.integrableOn]
  linarith

theorem quarterIndex (T : ℝ) (d j : ℕ) :
    halfScale T (d*j+1) = T*((1/2:ℝ)^d)^j * (1/4) := by
  unfold halfScale
  rw [← pow_mul,div_pow,one_pow,pow_succ,pow_succ]
  ring

theorem estimatesFromQuarter (path : Paths.PathData P F α μ X u)
    (mΦ : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (low : positiveBoxes Φ) (ht : 0 < T) (hb : 0 < β) (hb' : β < 1)
    (ratio : ∃ d : ℕ, β = (1/2:ℝ)^d) (hr : 0 < ρ)
    (step : powerSteps P F X k ρ T A) (ha : 0 < a) (hB : 0 < B) (hq : 1 < q)
    (cut : quarterInput P F X k T β M a B q) :
    ∃ c D : ℝ, 0 < c ∧ 0 ≤ D ∧ boxEstimates P F Φ X k ρ T β M c D := by
  obtain ⟨d,e⟩ := ratio
  obtain ⟨c,hc,pos⟩ := quarterPositive P ha hB hq (fun ν => (dom ν).1) low
  have hA := step.1
  obtain ⟨_,_,uni⟩ := powerUniform ht (by norm_num) (by norm_num) (stepsToPowers path step).1
  refine ⟨c,3*cutFactor A B ρ,hc,by unfold cutFactor; positivity,fun j x => ?_⟩
  let s := T*β^j
  have hs : 0 < s := by unfold s; positivity
  have st : s ≤ T := mul_le_of_le_one_right ht.le (pow_le_one₀ hb.le hb'.le)
  have i : halfScale T (d*j+1) / s = 1/4 := by
    rw [quarterIndex,← e]
    change s*(1/4)/s = _
    field_simp
  refine ⟨d*j+1,le_of_eq i,fun E ms sub => ?_⟩
  have h (y) (hy : y ∈ Icc (-1:ℝ) 1) := cut j x y hy E ms sub
  refine ⟨fun y hy => ?_,profileFromQuarter step hs st ms h⟩
  have r := smallScale hs st (by norm_num : (0:ℝ)<1/4) le_rfl
  have i₀ := (uni _ (boxPoint x s y) r.1 (by linarith [r.2.1])).1
  have i₁ : Integrable (atZoom Φ X k (s*(1/4)) T (boxPoint x s y)) P :=
    i₀.mono' (observationMeas path mΦ _ _ _ _).aestronglyMeasurable (ae_of_all _ fun w => by
      rw [Real.norm_of_nonneg (show 0 ≤ atZoom Φ X k (s*(1/4)) T (boxPoint x s y) w from (dom _).1)]
      exact (dom _).2)
  have h₁ := pos E _ (h y ⟨by linarith [hy.1],by linarith [hy.2]⟩) i₁.integrableOn
  change _ ≤ ∫ w in E, unitField Φ X k ρ T s x (halfScale T (d*j+1)/s) w y ∂P
  rw [i]
  unfold unitField
  rw [integral_const_mul]
  have p : 1 ≤ (1/4:ℝ)^(-ρ) := by
    rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 1/4)]
    exact one_le_inv₀ (by positivity) |>.mpr
      (Real.rpow_le_one (by norm_num) (by norm_num) hr.le)
  exact h₁.trans (le_mul_of_one_le_left
    ((mul_nonneg hc.le measureReal_nonneg).trans h₁) p)

/-- The one-centre witness uses only raw heat moments at the 1/4 cut.
All later weight estimates and the initial-time bounds use the same
five instances of the deterministic restart upper bounds. -/
theorem fixedFromQuarter (path : Paths.PathData P F α μ X u) (mΦ : Measurable Φ)
    (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν) (ht : 0 < T)
    (hr : 0 < ρ) (hr' : ρ < 1/2) {C : ℝ} (he : hitEstimates H C) (hb : 0 < β) (hb' : β < 1)
    (ratio : ∃ d : ℕ, β = (1/2:ℝ)^d) (low : positiveBoxes Φ)
    (step : powerSteps P F X (SHEClosed.Joint.scaling α γ) ρ T A)
    (half : halfInput P F Φ X (SHEClosed.Joint.scaling α γ) ρ T)
    (cov : covarianceInput P F Φ X (SHEClosed.Joint.scaling α γ) T)
    (drift : driftInput P F X (SHEClosed.Joint.scaling α γ) T β M)
    (ha : 0 < a) (hB : 0 < B) (hq : 1 < q)
    (cut : quarterInput P F X (SHEClosed.Joint.scaling α γ) T β M a B q)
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
  obtain ⟨c,D,hc,hd,est⟩ :=
    estimatesFromQuarter path mΦ dom low ht hb hb' ratio hr step ha hB hq cut
  exact fixedFromOneCentre (γ := γ) path mΦ dom ht hr hr' he hb hb' (stepsToPowers path step)
    half cov drift hc hd est geometry

end CriticalGeometry
