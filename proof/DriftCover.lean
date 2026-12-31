import HitLaw

/- Charge trajectories which avoid all boxes through level 2n−1
to a geometric drift factor, then cover the inner interval at level 2n. -/
open MeasureTheory Set Filter Unified SheTheorem
open scoped Topology NNReal ENNReal
namespace CriticalGeometry

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {G : Filtration ℕ m}
    {α γ β k ρ T A C M b c r : ℝ} {K : ℕ → Set Ω} {V : ℕ → Ω → ℝ}

noncomputable def avoids (K : ℕ → Set Ω) (n d : ℕ) :=
  {w | ∀ j, n ≤ j → j < n+d → w ∉ K j}

omit m in
theorem avoidsNext (K : ℕ → Set Ω) (n d : ℕ) :
    avoids K n (d+1) = avoids K n d ∩ (K (n+d))ᶜ := by
  ext w
  constructor
  · intro h
    exact ⟨fun j hj hj' => h j hj (by omega),h (n+d) (by omega) (by omega)⟩
  · rintro ⟨h,t⟩ j hj hj'
    rcases lt_or_eq_of_le (show j ≤ n+d by omega) with p|p
    · exact h _ hj p
    · exact p ▸ t

theorem avoidsMeas (mk : ∀ n, MeasurableSet[G n] (K n)) (n d : ℕ) :
    MeasurableSet[G (n+d)] (avoids K n d) := by
  induction d with
  | zero =>
    rw [show avoids K n 0 = univ by ext; simp [avoids]; omega]
    exact MeasurableSet.univ
  | succ d ih =>
    rw [avoidsNext]
    exact G.mono (show n+d ≤ n+d.succ by omega) _ (ih.inter (mk _).compl)

variable [IsProbabilityMeasure P]

theorem driftAvoidance {q : ℝ} (hq : 0 ≤ q)
    (mk : ∀ n, MeasurableSet[G n] (K n)) (i : ∀ n, Integrable (V n) P)
    (nn : ∀ n, 0 ≤ᵐ[P] V n) (bnd : ∀ n, (∫ w, V n w ∂P) ≤ A)
    (drift : ∀ n, ∀ᵐ w ∂P, w ∉ K n → P[V (n+1) | G n] w ≤ q * V n w)
    (n d : ℕ) : (∫ w in avoids K n d, V (n+d) w ∂P) ≤ q^d * A := by
  induction d with
  | zero =>
    rw [pow_zero,one_mul]
    exact (setIntegral_le_integral (i _) (nn _)).trans (bnd n)
  | succ d ih =>
    let S := avoids K n d ∩ (K (n+d))ᶜ
    have ms : MeasurableSet[G (n+d)] S := (avoidsMeas mk n d).inter (mk _).compl
    rw [avoidsNext,← setIntegral_condExp (G.le (n+d)) (i _) ms]
    have z : ∀ᵐ w ∂P.restrict S, P[V (n+d+1) | G (n+d)] w ≤ q * V (n+d) w := by
      filter_upwards [ae_restrict_mem (G.le _ _ ms),ae_restrict_of_ae (drift (n+d))] with w h e
      exact e h.2
    have cmp := integral_mono_ae integrable_condExp.integrableOn
      (((i (n+d)).const_mul q).integrableOn) z
    rw [integral_const_mul] at cmp
    have cut : (∫ w in S, V (n+d) w ∂P) ≤ (∫ w in avoids K n d, V (n+d) w ∂P) :=
      setIntegral_mono_set (i _).integrableOn (ae_restrict_of_ae (nn _))
        (ae_of_all _ fun _ hw => hw.1)
    rw [pow_succ',mul_assoc]
    exact cmp.trans (mul_le_mul_of_nonneg_left (cut.trans ih) hq)

theorem driftHit {E : Set Ω} {S : Set Ω} {j : ℕ}
    (ms : MeasurableSet[G j] S)
    (i : Integrable (E.indicator (fun _ => (1:ℝ))) P) (iv : Integrable (V j) P)
    (cond : ∀ᵐ w ∂P, P[E.indicator (fun _ => (1:ℝ)) | G j] w ≤ C * V j w) :
    P.real (E ∩ S) ≤ C * ∫ w in S, V j w ∂P := by
  have ex : Integrable (E.indicator (fun _ => (1:ℝ))) (P.restrict S) := i.integrableOn
  have me : NullMeasurableSet E (P.restrict S) := by
    rw [show E = (E.indicator (fun _ => (1:ℝ))) ⁻¹' {1} by
      ext w; by_cases h : w ∈ E <;> simp [h]]
    exact ex.aemeasurable.nullMeasurable (measurableSet_singleton _)
  rw [← measureReal_restrict_apply₀ me,← hitIntegral ex,← setIntegral_condExp (G.le j) i ms,
    ← integral_const_mul]
  exact integral_mono_ae integrable_condExp.integrableOn (iv.const_mul _).integrableOn
    (ae_restrict_of_ae cond)

noncomputable def gridSize (b c r : ℝ) := ⌊(c-b)/r⌋₊ + 1

theorem gridBound (bc : b < c) (hr : 0 < r) :
    (gridSize b c r : ℝ) * r ≤ c-b+r := by
  have t := (le_div_iff₀ hr).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr bc.le) hr.le))
  unfold gridSize
  push_cast
  linarith

theorem gridMem (bc : b < c) (hr : 0 < r) {i : ℕ} (hi : i ∈ Finset.range (gridSize b c r)) :
    b+(i:ℝ)*r ∈ Icc b c := by
  have t : i ≤ ⌊(c-b)/r⌋₊ := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have q := (le_div_iff₀ hr).mp ((Nat.cast_le.mpr t).trans
    (Nat.floor_le (div_nonneg (sub_nonneg.mpr bc.le) hr.le)))
  exact ⟨le_add_of_nonneg_right (by positivity),by linarith⟩

theorem gridCover (hr : 0 < r) {y : ℝ} (hy : y ∈ Icc b c) :
    ∃ i ∈ Finset.range (gridSize b c r), y ∈ Ioo (b+(i:ℝ)*r-r) (b+(i:ℝ)*r+r) := by
  let i := ⌊(y-b)/r⌋₊
  have hi : i ≤ ⌊(c-b)/r⌋₊ := Nat.floor_mono
    (div_le_div_of_nonneg_right (sub_le_sub_right hy.2 b) hr.le)
  have p := (le_div_iff₀ hr).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hy.1) hr.le))
  have q := (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one ((y-b)/r))
  refine ⟨i,Finset.mem_range.mpr (Nat.lt_succ_of_le hi),?_⟩
  unfold i
  constructor <;> linarith


noncomputable def gridRadius (T β : ℝ) (n : ℕ) := Real.sqrt T * β^n

theorem gridRadiusEq (T : ℝ) (hb : 0 < β) (n : ℕ) :
    Real.sqrt (T*β^(n+n)) = gridRadius T β n := by
  rw [Real.sqrt_mul' T (show 0 ≤ β^(n+n) by positivity),pow_add,← sq,Real.sqrt_sq (by positivity)]
  rfl

noncomputable def gridCentre (b c T β : ℝ) (i : ℕ) :=
  min c (b + (i.unpair.2:ℝ) * gridRadius T β i.unpair.1)

theorem gridCentreMem (bc : b < c) (ht : 0 < T) (hb : 0 < β) (i : ℕ) :
    gridCentre b c T β i ∈ Icc b c :=
  ⟨le_min bc.le (le_add_of_nonneg_right (by unfold gridRadius; positivity)),min_le_left _ _⟩

theorem gridCentrePair (bc : b < c) (ht : 0 < T) (hb : 0 < β) {n i : ℕ}
    (hi : i ∈ Finset.range (gridSize b c (gridRadius T β n))) :
    gridCentre b c T β (Nat.pair n i) = b + (i:ℝ)*gridRadius T β n := by
  have p : 0 < gridRadius T β n := by unfold gridRadius; positivity
  simp only [gridCentre,Nat.unpair_pair,min_eq_right (gridMem bc p hi).2]

theorem gridDecay (bc : b < c) (ht : 0 < T) (hb : 0 < β) (hb' : β < 1)
    (ha : 0 ≤ A) (n : ℕ) :
    (gridSize b c (gridRadius T β n) : ℝ) * (A * (β * Real.sqrt β)^n) ≤
      ((c-b+Real.sqrt T)*A/Real.sqrt T) * (Real.sqrt β)^n := by
  have p : 0 < gridRadius T β n := by unfold gridRadius; positivity
  have u : gridRadius T β n ≤ Real.sqrt T :=
    mul_le_of_le_one_right (by positivity) (pow_le_one₀ hb.le hb'.le)
  have h := (gridBound bc p).trans (add_le_add le_rfl u)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < Real.sqrt T),mul_pow]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h ha) (by positivity : 0 ≤ (Real.sqrt β)^n))
  unfold gridRadius
  ring

theorem sumRealGeometric {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    {E : ℕ → Set Ω} (bound : ∀ᶠ n in atTop, P.real (E n) ≤ A * q^n) :
    (∑' n, P (E n)) ≠ ∞ := by
  have s : Summable (fun n => P.real (E n)) :=
    Summable.of_norm_bounded_eventually ((summable_geometric_of_lt_one hq hq').mul_left A) (by
      rw [Nat.cofinite_eq_atTop]
      filter_upwards [bound] with n hn
      simpa only [Real.norm_of_nonneg measureReal_nonneg] using hn)
  simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)] using s.tsum_ofReal_ne_top

variable {F : Filtration ℝ≥0 m} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    {u : Paths.Field Ω} {H Φ : FiniteMeasure ℝ → ℝ} {Γ : Ω → Set ℝ}

noncomputable def markedBox (X : Paths.Process Ω) (k T β M x : ℝ) (j : ℕ) :=
  {w | hitBox M (zoomState (X (T-T*β^j).toNNReal w) (T*β^j) k x)}

noncomputable def driftWeight (X : Paths.Process Ω) (k T β x : ℝ) (j : ℕ) :=
  atZoom (wide 128) X k (T*β^j) T x

noncomputable def driftInput (P : Measure Ω) (F : Filtration ℝ≥0 m) (X : Paths.Process Ω)
    (k T β M : ℝ) : Prop :=
  ∀ x j, ∀ᵐ w ∂P, w ∉ markedBox X k T β M x j →
    P[driftWeight X k T β x (j+1) | F (T-T*β^j).toNNReal] w ≤
      (β * Real.sqrt β) * driftWeight X k T β x j w

omit [IsProbabilityMeasure P] in
theorem markedMeas (path : Paths.PathData P F α μ X u) (ht : 0 < T)
    (hb : 0 < β) (hb' : β < 1) (k M x : ℝ) (j : ℕ) :
    MeasurableSet[preterminal F ht hb hb' j] (markedBox X k T β M x j) := by
  let Y := X (T-T*β^j).toNNReal
  have a : Measurable[preterminal F ht hb hb' j] Y := path.adapted _
  have z (d : ℝ) (hd : 0 < d) :
      Measurable[preterminal F ht hb hb' j]
        (atZoom (fun ν => heatMoment ν d) X k (T*β^j) T x) :=
    @zoomApply _ Ω (preterminal F ht hb hb' j) Y a (heatMomentMeas hd) _ _ _
  exact (measurableSet_le measurable_const (z 1 zero_lt_one)).inter
    (measurableSet_le (z 128 (by norm_num)) measurable_const)

theorem oneCentreAvoid (path : Paths.PathData P F α μ X u) {ht : 0 < T}
    (hb : 0 < β) (hb' : β < 1) (hr : 0 < ρ)
    (q : uniformPower P X k ρ T 128 (1/4) A) (ha : 0 ≤ A) (he : hitEstimates H C)
    (law : hitLaw P F H X k ht Γ) (drift : driftInput P F X k T β M) (x : ℝ) (n : ℕ) :
    P.real (ballHit Γ x (gridRadius T β n) ∩ avoids (markedBox X k T β M x) n n) ≤
      (C * (A*T^ρ)) * (β*Real.sqrt β)^n := by
  let G := preterminal F ht hb hb'
  let V := driftWeight X k T β x
  let K := markedBox X k T β M x
  have pos (j : ℕ) : 0 < T*β^j := by positivity
  have le (j : ℕ) : T*β^j ≤ T := mul_le_of_le_one_right ht.le (pow_le_one₀ hb.le hb'.le)
  have i (j) : Integrable (V j) P := (q _ x (pos j) (le j)).1
  have nn (j) : 0 ≤ᵐ[P] V j := ae_of_all _ fun _ => wideNonneg _ _
  have bnd (j) : (∫ w, V j w ∂P) ≤ A*T^ρ :=
    (q _ x (pos j) (le j)).2.trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (pos j).le (le j) hr.le) ha)
  have mk (j) : MeasurableSet[G j] (K j) := markedMeas path ht hb hb' k M x j
  have b := driftAvoidance (by positivity : 0 ≤ β * Real.sqrt β) mk i nn bnd (drift x) n n
  have a := law.2 _ x (pos (n+n)) (le _)
  rw [gridRadiusEq T hb] at a
  have ii := hitIntegrable (G := dyadicInfo F ht)
    (law.1 x (gridRadius T β n) (by unfold gridRadius; positivity))
  have cmp := driftHit (avoidsMeas mk n n) ii (i (n+n))
    (a.mono fun w hw => hw.trans_le (he.2.1 _))
  exact cmp.trans ((mul_le_mul_of_nonneg_left b he.1).trans_eq (by ring))


noncomputable def gridBox (X : Paths.Process Ω) (k T β M b c : ℝ) (N j i : ℕ) :=
  if N ≤ j then markedBox X k T β M (gridCentre b c T β i) j else ∅

theorem coverAvoid (path : Paths.PathData P F α μ X u) {ht : 0 < T}
    (hb : 0 < β) (hb' : β < 1) (hr : 0 < ρ)
    (q : uniformPower P X k ρ T 128 (1/4) A) (ha : 0 ≤ A) (he : hitEstimates H C)
    (law : hitLaw P F H X k ht Γ) (drift : driftInput P F X k T β M) (bc : b < c) (N : ℕ) :
    (∑' n, P {w | (Γ w ∩ Icc b c).Nonempty ∧
      ∀ j, n ≤ j → j ≤ 2*n → w ∉ ⋃ i, gridBox X k T β M b c N j i}) ≠ ∞ := by
  let D := C * (A*T^ρ)
  have nd : 0 ≤ D := mul_nonneg he.1 (by positivity)
  have hq : Real.sqrt β < 1 := (Real.sqrt_lt hb.le zero_le_one).mpr (by simpa using hb')
  refine sumRealGeometric (A := (c-b+Real.sqrt T)*D/Real.sqrt T)
    (Real.sqrt_nonneg β) hq ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  let r := gridRadius T β n
  have pr : 0 < r := by unfold r gridRadius; positivity
  let event (i : ℕ) := ballHit Γ (b+(i:ℝ)*r) r ∩
    avoids (markedBox X k T β M (b+(i:ℝ)*r)) n n
  let I := Finset.range (gridSize b c r)
  have sub : {w | (Γ w ∩ Icc b c).Nonempty ∧
      ∀ j, n ≤ j → j ≤ 2*n → w ∉ ⋃ i, gridBox X k T β M b c N j i} ⊆ ⋃ i ∈ I, event i := by
    rintro w ⟨⟨y,hy,yc⟩,bad⟩
    obtain ⟨i,hi,hz⟩ := gridCover pr yc
    refine mem_iUnion₂.mpr ⟨i,hi,⟨y,hy,hz⟩,fun j hj hj' mem => ?_⟩
    apply bad j hj (by omega)
    refine mem_iUnion.mpr ⟨Nat.pair n i,?_⟩
    rw [gridBox,ite_eq_left (hn.trans hj),gridCentrePair bc ht hb hi]
    exact mem
  refine ((measureReal_mono sub (measure_ne_top P _)).trans (measureReal_biUnion_finset_le I event)).trans ?_
  have cnt := Finset.sum_le_card_nsmul I (fun i => P.real (event i)) (D * (β*Real.sqrt β)^n)
    (fun i _ => oneCentreAvoid path hb hb' hr q ha he law drift (b+(i:ℝ)*r) n)
  rw [nsmul_eq_mul,show I.card = gridSize b c r from Finset.card_range _] at cnt
  exact cnt.trans (gridDecay bc ht hb hb' nd n)

omit [IsProbabilityMeasure P] in
theorem preterminalCut (F : Filtration ℝ≥0 m) (ht : 0 < T) (hb : 0 < β) (hb' : β < 1)
    (j : ℕ) : ∃ n, preterminal F ht hb hb' j ≤ dyadicInfo F ht n := by
  have pos : 0 < T*β^j := by positivity
  obtain ⟨n,hn⟩ := ((sqrtHalfZero T).eventually (gt_mem_nhds (Real.sqrt_pos.mpr pos))).exists
  have h := (Real.sqrt_lt_sqrt_iff (halfScaleRange ht n).1.le).mp hn
  exact ⟨n,F.mono (Real.toNNReal_mono (sub_le_sub_left h.le T))⟩

omit [IsProbabilityMeasure P] in
theorem emptyLocalMoments {J : Filtration ℕ m} {j : ℕ} (cut : ∃ n, G j ≤ J n)
    (P : Measure Ω) (O : Set ℝ) (C : ℝ) (D : ℕ → Ω → ℝ → ℝ) :
    localMoments P G j ∅ O C D J := by
  obtain ⟨n,hn⟩ := cut
  refine ⟨@MeasurableSet.empty Ω (G j),0,n,fun _ _ => rfl,hn,fun S _ h => ?_⟩
  rw [subset_empty_iff.mp h]
  simp

/-- Interior finite-test moments are required only for sufficiently fine levels
and individual centres. The drift argument supplies the visits independently. -/
noncomputable def interiorTests (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (Φ : FiniteMeasure ℝ → ℝ) (X : Paths.Process Ω) (k ρ : ℝ) {T β : ℝ}
    (ht : 0 < T) (hb : 0 < β) (hb' : β < 1) (M : ℝ) (O : Set ℝ) (b c : ℝ) : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ᶠ j in atTop, ∀ x ∈ Icc b c,
    localMoments P (preterminal F ht hb hb') j (markedBox X k T β M x j)
      O D (dyadicField Φ X k ρ T) (dyadicInfo F ht)

theorem visitsFromDrift (path : Paths.PathData P F α μ X u) {ht : 0 < T}
    (hb : 0 < β) (hb' : β < 1) (hr : 0 < ρ)
    (q : uniformPower P X k ρ T 128 (1/4) A) (ha : 0 ≤ A) (he : hitEstimates H C)
    (law : hitLaw P F H X k ht Γ) (drift : driftInput P F X k T β M) (bc : b < c)
    {O : Set ℝ} (test : interiorTests P F Φ X k ρ ht hb hb' M O b c) :
    testVisits P (preterminal F ht hb hb') {w | (Γ w ∩ Icc b c).Nonempty}
      O (dyadicField Φ X k ρ T) (dyadicInfo F ht) := by
  obtain ⟨D,pD,t⟩ := test
  obtain ⟨N,hN⟩ := eventually_atTop.mp t
  refine ⟨gridBox X k T β M b c N,D,pD,coverAvoid path hb hb' hr q ha he law drift bc N,
    fun j i => ?_⟩
  unfold gridBox
  split
  · exact hN _ (by assumption) _ (gridCentreMem bc ht hb i)
  · exact emptyLocalMoments (preterminalCut F ht hb hb' j) P O D _

/-- Fixed-time geometry from the one-step spectral drift. The occurrence
of visits is proved by the explicit finite covers. The remaining interior
tests ask only for moments on individual boxes. -/
theorem fixedFromDrift (path : Paths.PathData P F α μ X u) (mΦ : Measurable Φ)
    (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν) (ht : 0 < T)
    (hr : 0 < ρ) (hr' : ρ < 1/2) (he : hitEstimates H C) (hb : 0 < β) (hb' : β < 1)
    (pr : powerLaws P μ X (SHEClosed.Joint.scaling α γ) ρ T)
    (half : halfInput P F Φ X (SHEClosed.Joint.scaling α γ) ρ T)
    (cov : covarianceInput P F Φ X (SHEClosed.Joint.scaling α γ) T)
    (drift : driftInput P F X (SHEClosed.Joint.scaling α γ) T β M)
    (tests : ∀ a b c d : ℚ, (a:ℝ) < b → (b:ℝ) < c → (c:ℝ) < d →
      interiorTests P F Φ X (SHEClosed.Joint.scaling α γ) ρ ht hb hb' M (Ioo (a:ℝ) d) b c)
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
  obtain ⟨A,ha,q⟩ := powerUniform ht (by norm_num) (by norm_num) pr.1
  refine fixedFromHitLaw (γ := γ) path mΦ dom ht hr hr' he hb hb' pr half cov ?_
  intro v mv cv eq
  have law := geometry v mv cv eq
  exact ⟨law,fun a b c d ab bc cd =>
    visitsFromDrift path hb hb' hr q ha he law drift bc (tests a b c d ab bc cd)⟩

end CriticalGeometry
