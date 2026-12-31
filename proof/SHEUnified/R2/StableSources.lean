import SHEUnified.R2.CanonicalHeat
import SHEUnified.R2.SupportedRemoval

open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace SHEUnified.R2
open Unified Unified.Theory10 Unified.Stable Unified.Tail
open Unified.Theory07.Killing (Wiener Wiener_brownian)
open Unified.Conv Unified.Couple.Lip
open scoped Unified.Conv

universe u

/-- All finite sums. No moment or global L¹ assumption on an input density
is used for patching. The capped fields and real-valued mild state pairings
with these actual inputs are given at the outset. -/
inductive StableSources {Ω : Type u} [m : MeasurableSpace Ω] (F : Filtration ℝ≥0 m)
    (T : ℝ≥0) : Type u where
  | empty
  | density (base : StableSources F T) (q : Ω × ℝ≥0 × ℝ → ℝ) (meas : Measurable q)
      (known : ∀ᵐ p ∂box T univ, Measurable[F p.1] (fun ω => q (ω,p)))
  | inserted {n : ℕ} (base : StableSources F T) (I : Inserts F n)

def startKernel
    (D : Option (ℝ × ℝ)) (μ : FiniteMeasure ℝ) (d x : ℝ) : ℝ :=
  ∫ y, stableKernel D d y x ∂μ.toMeasure

def insertedKernel
    (D : Option (ℝ × ℝ)) (r : WithTop ℝ≥0) (μ : FiniteMeasure ℝ) (p : ℝ × ℝ) : ℝ :=
  startKernel D μ (p.1 - r.untopA) p.2

def densityKernel
    {Ω : Type*} (D : Option (ℝ × ℝ)) (q : Ω × ℝ≥0 × ℝ → ℝ) (ω : Ω) (p : ℝ × ℝ) : ℝ :=
  ∫ z, q (ω,z) * stableKernel D (p.1-z.1) z.2 p.2 ∂box p.1.toNNReal univ

def givenField
    {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} {T : ℝ≥0}
    (D : Option (ℝ × ℝ)) (ξ : Ω → FiniteMeasure ℝ) :
    StableSources F T → Ω → ℝ × ℝ → ℝ
  | .empty => fun ω p => startKernel D (ξ ω) p.1 p.2
  | .density R q _ _ => givenField D ξ R + densityKernel D q
  | .inserted R I => beforeInput I (givenField D ξ R) (insertedKernel D)

def givenValue
    {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} {T : ℝ≥0}
    (ξ : Ω → FiniteMeasure ℝ) (s : ℝ≥0) (f : ℝ≥0 × ℝ → ℝ) :
    StableSources F T → Ω → ℝ
  | .empty => startRead ξ f
  | .density R q _ _ => givenValue ξ s f R + sourceRead s f q
  | .inserted R I => givenValue ξ s f R + impulseRead s I (impulseTest f)

def givenStart
    {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} {T : ℝ≥0}
    (D : Option (ℝ × ℝ)) (ξ : Ω → FiniteMeasure ℝ) (R : StableSources F T)
    (s : ℝ≥0) (φ : ℝ → ℝ) : Ω → ℝ :=
  givenValue ξ s (stableTest D s φ) R

def originalSources
    {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} {P : Measure Ω} {T : ℝ≥0} :
    MildSource F P T → StableSources F T
  | .empty => .empty
  | .density R q hq => .density (originalSources R) q hq.meas
      ((ae_restrict_mem (μ := timeSpace) (measurableSet_Ioc.prod MeasurableSet.univ)).mono
        fun p hp => hq.known p.1 hp.1.2 p.2)
  | .inserted R I => .inserted (originalSources R) I

theorem free_start_kernel
    (μ : FiniteMeasure ℝ) (d x : ℝ) : startKernel none μ d x = HeatStart.evolve μ d x := by
  apply integral_congr_ae
  exact ae_of_all _ fun y => by
    change heatKernel d (y - x) = heatKernel d (x - y)
    rw [← neg_sub x y,heatKernel_neg]

theorem original_sources_field
    {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} {P : Measure Ω} {T : ℝ≥0}
    (D : Option (ℝ × ℝ)) (ξ : Ω → FiniteMeasure ℝ) (R : MildSource F P T) :
    givenField D ξ (originalSources R) = stableInput ξ R D := by
  induction R with
  | empty =>
    cases D with
    | none =>
      funext ω p
      exact free_start_kernel (ξ ω) p.1 p.2
    | some I => rfl
  | density R q hq ih =>
    change givenField D ξ (originalSources R) + densityKernel D q = _
    rw [ih]
    cases D <;> rfl
  | inserted R I ih =>
    rw [originalSources,givenField,ih]
    cases D with
    | none =>
      have h : insertedKernel none = impulseFlow := by
        funext r μ p
        exact free_start_kernel μ _ _
      rw [h]
      rfl
    | some J => rfl

theorem original_sources_state
    {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} {P : Measure Ω} {T : ℝ≥0}
    (D : Option (ℝ × ℝ)) (ξ : Ω → FiniteMeasure ℝ) (R : MildSource F P T) :
    givenStart D ξ (originalSources R) = stableStart ξ R D := by
  funext s φ
  unfold givenStart stableStart
  induction R with
  | empty => rfl
  | density R q hq ih =>
    exact congrArg (fun z : Ω → ℝ => z + sourceRead s (stableTest D s φ) q) ih
  | inserted R I ih => rw [originalSources,givenValue,sourceValue,ih]

theorem given_value_zero
    {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {T : ℝ≥0} (ξ : Ω → FiniteMeasure ℝ) (s : ℝ≥0) (R : StableSources F T) :
    givenValue ξ s 0 R = 0 := by
  induction R with
  | empty =>
    ext ω
    simp [givenValue,startRead,massRead]
  | density R q hm hk ih =>
    ext ω
    simp [givenValue,ih,sourceRead]
  | inserted R I ih =>
    ext ω
    simp [givenValue,ih,impulseRead,impulseTest,massRead]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : I.time i ω ≤ (s : WithTop ℝ≥0)
    · exact ite_eq_left hi
    exact ite_eq_right hi

theorem stable_state_in_domain
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} (D : MarkedPRM a P F) {U : Set ℝ}
    (hu : MeasurableSet U) (hb : Bornology.IsBounded U) {T : ℝ≥0}
    (A : Option (ℝ × ℝ)) (ξ : Ω → FiniteMeasure ℝ) (R : StableSources F T)
    {c : ℝ≥0 → Ω → ℝ → ℝ} {H : ℕ → ℝ≥0 → Ω → ℝ → ℝ}
    {X : ℝ≥0 → ℕ → Ω → FiniteMeasure ℝ}
    (hx : ∀ s ≤ T, CapFormulas D s U c H (X s) (stableTest A s) (givenStart A ξ R s)) :
    ∀ s ≤ T, ∀ᵐ ω ∂P, ∀ᵐ x ∂(stateProcess (capTime D hu hb) T X s ω).toMeasure,
      x ∈ spatialDomain A := by
  intro s hs
  cases A with
  | none => simp [spatialDomain]
  | some I =>
    let V := openInterval I
    have hz : givenStart (some I) ξ R s (oneSet V.Vᶜ) = 0 := by
      change givenValue ξ s (V.test Wiener s (oneSet V.Vᶜ)) R = 0
      rw [V.outside_test Wiener,given_value_zero]
    have hy := (V.supported D Wiener (N := X s) (Z := givenStart (some I) ξ R s)
      hz (hx s hs) (ae_of_all _ fun _ _ => le_rfl) (capTime D hu hb)).2
    simp only [stateProcess,min_eq_left hs]
    exact hy.mono fun _ h => h.2

theorem given_field_outside
    {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} {T : ℝ≥0}
    (I : ℝ × ℝ) (ξ : Ω → FiniteMeasure ℝ) (R : StableSources F T) (ω : Ω) (r : ℝ) :
    ∀ᵐ x ∂(volume : Measure ℝ), x ∉ spatialDomain (some I) →
      givenField (some I) ξ R ω (r,x) = 0 := by
  let V := openInterval I
  induction R with
  | empty => exact killed_mass_outside V Wiener Wiener_brownian (ξ ω) r
  | density R q hm hk ih =>
    filter_upwards [ih,killed_source_outside V Wiener Wiener_brownian q ω r] with x h1 h2 hn
    change givenField (some I) ξ R ω (r,x) + V.source Wiener q ω (r,x) = 0
    rw [h1 hn,h2 hn,zero_add]
  | inserted R J ih =>
    have e := ae_all_iff.mpr fun i =>
      killed_mass_outside V Wiener Wiener_brownian (J.mass i ω) (r - (J.time i ω).untopA)
    filter_upwards [ih,e] with x h1 h2 hn
    rw [givenField,beforeInput,h1 hn,zero_add]
    apply Finset.sum_eq_zero
    intro i _
    split
    · exact h2 i hn
    rfl

theorem full_stable_field_in_domain
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} (D : MarkedPRM a P F) {U : Set ℝ}
    (hu : MeasurableSet U) (hb : Bornology.IsBounded U) {T : ℝ≥0}
    (A : Option (ℝ × ℝ)) (ξ : Ω → FiniteMeasure ℝ) (R : StableSources F T)
    {c u : ℝ≥0 → Ω → ℝ → ℝ} {L : ℝ}
    (pc : PredictableField F c) (hL : 0 ≤ L)
    (hbound : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ,
      0 ≤ c p.1 ω p.2 ∧ c p.1 ω p.2 ≤ L ∧ (p.2 ∉ U → c p.1 ω p.2 = 0))
    (h : HorizonFull D (stableHeat A) T univ c u (givenField A ξ R)) :
    ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, p.2 ∉ spatialDomain A → u p.1 ω p.2 = 0 := by
  cases A with
  | none => simp [spatialDomain]
  | some I =>
    let V := openInterval I
    obtain ⟨d,hd,_,he⟩ := bounded_coefficient_version hu pc hL hbound
    have hw := full_horizon_transport D hu hb (stable_heat_restricts (some I)) pc hd he h
    obtain ⟨X,hx,ex⟩ := hw.2.2 T le_rfl
    have hout := outside_killed_jump D hu hb V Wiener Wiener_brownian hd hw.1 hw.2.1 hx
    filter_upwards [hout,ex] with ω ho hω
    have hv : Clock.spaceTime T ≤ (volume : Measure (ℝ × ℝ)) := by
      rw [spaceTime_eq]
      exact Measure.restrict_le_self
    have hxt := Measure.ae_ae_of_ae_prod (show ∀ᵐ p ∂Clock.spaceTime T,
      p.2 ∉ V.V → X T ω p = 0 from ae_mono hv ho)
    have hst : ∀ᵐ p ∂Clock.spaceTime T, p.2 ∈ V.V ∨ slice u ω p = 0 := by
      have hm : MeasurableSet {p : ℝ × ℝ | p.2 ∈ V.V ∨ slice u ω p = 0} :=
        (measurable_snd V.opened.measurableSet).union
          (measurableSet_eq_fun (slice_meas (show Pred F u from h.1) ω) measurable_const)
      unfold Clock.spaceTime at hω ⊢
      apply (Measure.ae_prod_iff_ae_ae hm).mpr
      filter_upwards [Measure.ae_ae_of_ae_prod hω,hxt] with r hr hx'
      filter_upwards [hr,hx',given_field_outside I ξ R ω r] with x h1 h2 h3
      apply or_iff_not_imp_left.mpr
      intro hn
      rw [h1,h3 hn,h2 hn,zero_add]
    rw [← real_time_strip T] at hst
    have hm : Measurable (Prod.map NNReal.toReal (id : ℝ → ℝ)) := by fun_prop
    filter_upwards [ae_of_ae_map hm.aemeasurable hst] with p hp hn
    simpa [Prod.map,slice] using hp.resolve_left hn

end SHEUnified.R2

