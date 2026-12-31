import BoundaryLimit

/- A local test for positive mass. Use a bounded continuous quadratic
minorant of the positive-event indicator, so weak limits of the scalar
tests suffice. Only finite-scale moments need stochastic estimates. -/
open MeasureTheory Set Filter Unified SheTheorem
open scoped Topology NNReal ENNReal CompactlySupported
namespace CriticalGeometry

noncomputable def chanceTest (C z : ℝ) := max (2*C*z-z^2) 0

theorem chanceBound (C z : ℝ) : ‖chanceTest C z‖ ≤ C^2 := by
  unfold chanceTest
  rw [Real.norm_of_nonneg (le_max_right _ _ : 0 ≤ chanceTest C z)]
  exact max_le (by nlinarith [sq_nonneg (C-z)]) (sq_nonneg _)

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {C : ℝ} {S K E : Set Ω} {V : ℕ → Ω → ℝ} {Z : Ω → ℝ}

theorem quadraticChance [IsFiniteMeasure P] (pos : 0 < C) (mE : MeasurableSet[m] E)
    (i : ∀ n, Integrable (V n) P)
    (v : ∀ᵐ w ∂P, Tendsto (fun n => V n w) atTop (𝓝 (Z w)))
    (zero : ∀ w ∉ E, Z w = 0)
    (mom : ∀ᶠ n in atTop, IntegrableOn (fun w => V n w ^ 2) S P ∧
      P.real S ≤ (∫ w in S, V n w ∂P) ∧ (∫ w in S, V n w ^ 2 ∂P) ≤ C * P.real S) :
    P.real S ≤ C * ∫ w in S, E.indicator (fun _ => (1:ℝ)) w ∂P := by
  have ct : Continuous (chanceTest C) := by unfold chanceTest; fun_prop
  have mV (n) : AEStronglyMeasurable (fun w => chanceTest C (V n w)) (P.restrict S) :=
    ct.comp_aestronglyMeasurable (i n).aestronglyMeasurable.restrict
  have lim : ∀ᵐ w ∂P.restrict S,
      Tendsto (fun n => chanceTest C (V n w)) atTop (𝓝 (chanceTest C (Z w))) :=
    (ae_restrict_of_ae v).mono fun _ h => ct.continuousAt.tendsto.comp h
  have p : C * P.real S ≤ (∫ w in S, chanceTest C (Z w) ∂P) := by
    refine ge_of_tendsto (tendsto_integral_of_dominated_convergence (fun _ => C^2)
      mV (integrable_const _) (fun n => ae_of_all _ fun _ => chanceBound _ _) lim) ?_
    filter_upwards [mom] with n hn
    have a := (i n).integrableOn (s := S)
    have b := (integrable_const (C^2) (μ := P.restrict S)).mono' (mV n)
      (ae_of_all _ fun _ => chanceBound _ _)
    refine le_trans ?_ (integral_mono ((a.const_mul (2*C)).sub hn.1) b
      (fun _ => le_max_left _ _))
    rw [integral_sub' (a.const_mul _) hn.1,integral_const_mul]
    linarith [mul_le_mul_of_nonneg_left hn.2.1 pos.le,hn.2.2]
  have b : Integrable (fun w => chanceTest C (Z w)) (P.restrict S) :=
    (integrable_const _).mono' (aestronglyMeasurable_of_tendsto_ae atTop mV lim)
      (ae_of_all _ fun _ => chanceBound _ _)
  have j : Integrable (E.indicator (fun _ => (1:ℝ))) (P.restrict S) :=
    (integrable_const _).indicator mE
  have bd (w) : chanceTest C (Z w) ≤ C^2 * E.indicator (fun _ => (1:ℝ)) w := by
    by_cases hw : w ∈ E
    · rw [indicator_of_mem hw,mul_one]
      exact (le_abs_self _).trans (chanceBound _ _)
    · simp [hw,zero w hw,chanceTest]
  have h := p.trans (integral_mono b (j.const_mul (C^2)) bd)
  rw [integral_const_mul,sq,mul_assoc] at h
  exact le_of_mul_le_mul_left h pos

theorem localChance [IsProbabilityMeasure P] {m₀ : MeasurableSpace Ω} (le : m₀ ≤ m)
    (pos : 0 < C) (mE : MeasurableSet[m] E) (mK : MeasurableSet[m₀] K)
    (i : ∀ n, Integrable (V n) P)
    (v : ∀ᵐ w ∂P, Tendsto (fun n => V n w) atTop (𝓝 (Z w))) (zero : ∀ w ∉ E, Z w = 0)
    (mom : ∀ S, MeasurableSet[m₀] S → S ⊆ K → ∀ᶠ n in atTop,
      IntegrableOn (fun w => V n w ^ 2) S P ∧ P.real S ≤ (∫ w in S, V n w ∂P) ∧
        (∫ w in S, V n w ^ 2 ∂P) ≤ C * P.real S) :
    ∀ᵐ w ∂P, w ∈ K → C⁻¹ ≤ P[E.indicator (fun _ => (1:ℝ)) | m₀] w := by
  let q := E.indicator (fun _ => (1:ℝ))
  let Y := P[q | m₀]
  let A := K ∩ {w | Y w < C⁻¹}
  have ma : MeasurableSet[m₀] A := mK.inter
    (measurableSet_lt stronglyMeasurable_condExp.measurable measurable_const)
  have p := quadraticChance (m := m) (S := A) (P := P) (V := V) pos mE i v zero (mom A ma inter_subset_left)
  have b : (∫ w in A, C⁻¹ ∂P) ≤ ∫ w in A, Y w ∂P := by
    unfold Y
    rw [setIntegral_const,smul_eq_mul,setIntegral_condExp le
      (show Integrable q P from (integrable_const _).indicator mE) ma,mul_comm]
    exact (inv_mul_le_iff₀ pos).mpr p
  have j : IntegrableOn Y A P := integrable_condExp.integrableOn
  have nn : 0 ≤ᵐ[P.restrict A] (fun w => C⁻¹ - Y w) :=
    (ae_restrict_mem (le _ ma)).mono fun w hw => sub_nonneg.mpr (le_of_lt hw.2)
  have eq := (integral_eq_zero_iff_of_nonneg_ae nn
    ((integrable_const (C⁻¹)).sub j)).mp (by
      refine le_antisymm ?_ (integral_nonneg_of_ae nn)
      rw [integral_sub (integrable_const _) j]
      exact sub_nonpos.mpr b)
  filter_upwards [(ae_restrict_iff' (le _ ma)).mp eq] with w hw hk
  exact le_of_not_gt fun t => (sub_pos.mpr t).ne' (hw ⟨hk,t⟩)

variable {F : Filtration ℝ≥0 m} {G : Filtration ℕ m} {α γ k ρ β T : ℝ}
    {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {Φ : FiniteMeasure ℝ → ℝ} {B : Ω → Measure ℝ} {O : Set ℝ}

theorem boundaryTestZero (B : Measure ℝ) (g : C_c(ℝ, ℝ))
    (off : ∀ x ∉ O, g x = 0) (no : ¬ 0 < B O) : (∫ x, g x ∂B) = 0 := by
  have a : ∀ᵐ x ∂B, x ∉ O := ae_iff.mpr (by simpa using nonpos_iff_eq_zero.mp (not_lt.mp no))
  exact integral_eq_zero_of_ae (a.mono fun x hx => off x hx)

noncomputable def localMoments (P : Measure Ω) (G : Filtration ℕ m)
    (j : ℕ) (K : Set Ω) (O : Set ℝ) (C : ℝ) (D : ℕ → Ω → ℝ → ℝ)
    (H : Filtration ℕ m) : Prop :=
  MeasurableSet[G j] K ∧ ∃ (g : C_c(ℝ, ℝ)) (n : ℕ), (∀ x ∉ O, g x = 0) ∧ G j ≤ H n ∧
    ∀ S, MeasurableSet[G j] S → S ⊆ K →
      P.real S ≤ (∫ w in S, testPair g (D n) w ∂P) ∧
        ∀ᶠ r in atTop, IntegrableOn (fun w => testPair g (D r) w ^ 2) S P ∧
          (∫ w in S, testPair g (D r) w ^ 2 ∂P) ≤ C * P.real S

/-- The countable family allows all centres of all finite covers to contribute
at a level. The choice of a particular centre need not be measurable. -/
noncomputable def testVisits (P : Measure Ω) (G : Filtration ℕ m)
    (hit : Set Ω) (O : Set ℝ) (D : ℕ → Ω → ℝ → ℝ) (H : Filtration ℕ m) : Prop :=
  ∃ (K : ℕ → ℕ → Set Ω) (C : ℝ), 0 < C ∧
    (∑' n, P {w | w ∈ hit ∧ ∀ j, n ≤ j → j ≤ 2*n → w ∉ ⋃ i, K j i}) ≠ ∞ ∧
    ∀ j i, localMoments P G j (K j i) O C D H

variable [IsProbabilityMeasure P]

theorem dyadicMartingale (path : Paths.PathData P F α μ X u) (mΦ : Measurable Φ)
    (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν) (ht : 0 < T)
    (mom : dyadicMoments P Φ X k ρ T) (half : halfInput P F Φ X k ρ T) (g : C_c(ℝ, ℝ)) :
    Martingale (fun n => testPair g (dyadicField Φ X k ρ T n)) (dyadicInfo F ht) P := by
  have i (n x) : Integrable (fun w => dyadicField Φ X k ρ T n w x) P := by
    obtain ⟨_,h⟩ := mom n x x
    exact (h x ⟨le_rfl,le_rfl⟩).1
  have ad := dyadicMeas path mΦ ht k ρ
  refine martingaleTest g ad i (fun n => ?_) (dyadicStep half ht)
  obtain ⟨N,hg⟩ := compactBox g
  obtain ⟨C,hC⟩ := mom n (-N) N
  exact (spatialBounds g ((ad n).mono (MeasurableSpace.prod_mono
    ((dyadicInfo F ht).le n) le_rfl) le_rfl) (dyadicNonneg dom ht X k ρ n)
    (i n) (C := C) (fun x ne => (hC x (by_contra fun hx => ne (hg x hx))).2)).1

theorem positiveByTest (path : Paths.PathData P F α μ X u) (mΦ : Measurable Φ)
    (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν) (ht : 0 < T)
    (mom : dyadicMoments P Φ X k ρ T) (half : halfInput P F Φ X k ρ T)
    (lim : boundaryLimit P F Φ X k ρ ht B) (hO : MeasurableSet O)
    {j : ℕ} (hc : 0 < C)
    (test : localMoments P G j K O C (dyadicField Φ X k ρ T) (dyadicInfo F ht)) :
    ∀ᵐ w ∂P, w ∈ K → C⁻¹ ≤
      P[{w | 0 < B w O}.indicator (fun _ => (1:ℝ)) | G j] w := by
  obtain ⟨mk,g,n,off,le,h⟩ := test
  have ma := dyadicMartingale path mΦ dom ht mom half g
  have mB : Measurable B := lim.1.mono (iSup_le (dyadicInfo F ht).le) le_rfl
  have mE := measurableSet_lt (measurable_const (a := (0:ℝ≥0∞))) ((Measure.measurable_coe hO).comp mB)
  refine localChance (G.le j) hc mE mk ma.integrable (Z := fun w => ∫ x, g x ∂B w) ?_
    (fun w no => boundaryTestZero (B w) g off no) ?_
  · filter_upwards [lim.2.2] with w hw
    refine (hw.1 g).congr fun r => ?_
    exact testPairDensity g ((dyadicMeas path mΦ ht k ρ r).mono (MeasurableSpace.prod_mono
      ((dyadicInfo F ht).le r) le_rfl) le_rfl) (dyadicNonneg dom ht X k ρ r) w
  · intro S ms sub
    obtain ⟨a,b⟩ := h S ms sub
    filter_upwards [b,eventually_ge_atTop n] with r br nr
    exact ⟨br.1,a.trans_eq (ma.setIntegral_eq nr (le _ ms)),br.2⟩

theorem visitsByTests (path : Paths.PathData P F α μ X u) (mΦ : Measurable Φ)
    (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν) (ht : 0 < T) (hb : 0 < β) (hb' : β < 1)
    (mom : dyadicMoments P Φ X k ρ T) (half : halfInput P F Φ X k ρ T)
    (lim : boundaryLimit P F Φ X k ρ ht B) (hO : MeasurableSet O) {hit : Set Ω}
    (test : testVisits P (preterminal F ht hb hb') hit O (dyadicField Φ X k ρ T)
      (dyadicInfo F ht)) :
    visitInput P (preterminal F ht hb hb') hit {w | 0 < B w O} := by
  obtain ⟨K,C,hc,bad,moments⟩ := test
  have mB := lim.1.mono (dyadicBefore F ht hb hb') le_rfl
  have mE := measurableSet_lt (measurable_const (a := (0:ℝ≥0∞))) ((Measure.measurable_coe hO).comp mB)
  refine ⟨(stronglyMeasurable_const.indicator mE).aestronglyMeasurable,
    fun j => ⋃ i, K j i,C⁻¹,inv_pos.mpr hc,bad,fun j => ?_⟩
  filter_upwards [ae_all_iff.mpr fun i =>
    positiveByTest path mΦ dom ht mom half lim hO hc (moments j i)] with w hw hw'
  obtain ⟨i,hi⟩ := mem_iUnion.mp hw'
  exact hw i hi


/-- The first and second moments refer only to finite tests of the actual
process. The preterminal measurability and conditional positivity of the
limiting random measure are consequences, as is the entire two-centre bound. -/
theorem fixedFromCovariance (path : Paths.PathData P F α μ X u) (mΦ : Measurable Φ)
    (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν) (ht : 0 < T)
    (hr : 0 < ρ) (hr' : ρ < 1/2) (hc : 0 ≤ C) (hb : 0 < β) (hb' : β < 1)
    (pr : profileInput P X (SHEClosed.Joint.scaling α γ) ρ T)
    (half : halfInput P F Φ X (SHEClosed.Joint.scaling α γ) ρ T)
    (cov : covarianceInput P F Φ X (SHEClosed.Joint.scaling α γ) T)
    (geometry : ∀ v : Ω → ℝ → ℝ≥0,
      Measurable (fun z : Ω × ℝ => v z.1 z.2) → (∀ o, Continuous (v o)) →
      (∀ᵐ o ∂P, (X T.toNNReal o : Measure ℝ) = Paths.densityMeasure (v o)) →
      (∀ x r : ℝ, 0 < r → r ≤ Real.sqrt T →
        P.real {o | (frontier {y | (v o y : ℝ) = 0} ∩ Ioo (x-r) (x+r)).Nonempty} ≤
          C * r ^ (2*ρ)) ∧
      (∀ a b c d : ℚ, (a:ℝ) < b → (b:ℝ) < c → (c:ℝ) < d →
        testVisits P (preterminal F ht hb hb')
          {o | (frontier {y | (v o y : ℝ) = 0} ∩ Icc (b:ℝ) c).Nonempty}
          (Ioo (a:ℝ) d) (dyadicField Φ X (SHEClosed.Joint.scaling α γ) ρ T) (dyadicInfo F ht) ∧
        tailInput P (boundarySequence Φ X (SHEClosed.Joint.scaling α γ) ρ T)
          {o | frontier {y | (v o y : ℝ) = 0} ∩ Ioo (a:ℝ) d = ∅} b c)) :
    ∀ᵐ o ∂P, (∃ z : ℝ → ℝ≥0, Continuous z ∧
      (X T.toNNReal o : Measure ℝ) = Paths.densityMeasure z) ∧
      ∀ z : ℝ → ℝ≥0, Continuous z →
      (X T.toNNReal o : Measure ℝ) = Paths.densityMeasure z →
      ∀ I : Set ℝ, IsOpen I → (frontier {y | (z y : ℝ) = 0} ∩ I).Nonempty →
        dimH (frontier {y | (z y : ℝ) = 0} ∩ I) = ENNReal.ofReal (1 - 2 * ρ) := by
  have two := twoCentreFromCovariance path mΦ dom ht hr (by linarith) pr half cov
  have mom := dyadicMomentsOfProfile path mΦ dom ht pr
  obtain ⟨B,lim⟩ := dyadicLimit path mΦ dom ht mom half
  have mB : Measurable B := lim.1.mono (iSup_le (dyadicInfo F ht).le) le_rfl
  refine fixedFromCentres (γ := γ) path mΦ ht hr hr' hc hb hb' two B mB
    (lim.2.2.mono fun w hw => ⟨lim.2.1 w,hw.2⟩) ?_
  intro v mv cv eq
  obtain ⟨hit,boxes⟩ := geometry v mv cv eq
  refine ⟨hit,fun a b c d ab bc cd => ?_⟩
  obtain ⟨vis,tail⟩ := boxes a b c d ab bc cd
  exact ⟨visitsByTests path mΦ dom ht hb hb' mom half lim measurableSet_Ioo vis,tail⟩

end CriticalGeometry
