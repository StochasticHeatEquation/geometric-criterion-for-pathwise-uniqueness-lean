import SHEUnified.R2.FiniteSource
import SHEUnified.R2.KilledExtension

open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace SHEUnified.R2
open Unified Unified.Theory10 Unified.Stable Unified.Tail
open Unified.Conv Unified.Couple.Lip
open scoped Unified.Conv

/-- The real-time and nonnegative-time strips have the same reference measure. -/
theorem real_time_strip
    (T : ℝ≥0) :
    (box T univ).map (Prod.map NNReal.toReal (id : ℝ → ℝ)) = Clock.spaceTime T := by
  have he := NNReal.isEmbedding_coe.measurableEmbedding
    (by rw [NNReal.range_coe]; exact measurableSet_Ici)
  have ht : NNReal.toReal ⁻¹' Ioc (0:ℝ) (T:ℝ) = Ioc 0 T := by
    ext s
    simp
  rw [box,timeSpace,← Measure.prod_restrict,Measure.restrict_univ,
    ← Measure.map_prod_map _ _ he.measurable measurable_id,Measure.map_id,
    ← ht,← Measure.restrict_map he.measurable measurableSet_Ioc,
    he.map_comap,NNReal.range_coe,Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_self_of_subset_left (show Ioc (0:ℝ) (T:ℝ) ⊆ Ici 0 from fun _ hx => hx.1.le)]
  rfl

theorem source_value_zero
    {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} {P : Measure Ω}
    {T : ℝ≥0} (R : MildSource F P T) (ξ : Ω → FiniteMeasure ℝ) (s : ℝ≥0) :
    sourceValue ξ s 0 R = 0 := by
  induction R with
  | empty =>
    ext ω
    simp [sourceValue,startRead,massRead]
  | density R q hq ih =>
    ext ω
    simp [sourceValue,ih,sourceRead]
  | inserted R I ih =>
    ext ω
    simp [sourceValue,ih,impulseRead,impulseTest,massRead]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : I.time i ω ≤ (s : WithTop ℝ≥0)
    · exact if_pos hi
    exact if_neg hi

theorem killed_patched_state_support
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} (D : MarkedPRM a P F) {U : Set ℝ}
    (hu : MeasurableSet U) (hb : Bornology.IsBounded U) {T : ℝ≥0}
    (V : Unified.Theory10.Window) (W : Measure Traj) [IsProbabilityMeasure W]
    (ξ : Ω → FiniteMeasure ℝ) (R : MildSource F P T) {c : ℝ≥0 → Ω → ℝ → ℝ}
    {H : ℕ → ℝ≥0 → Ω → ℝ → ℝ} {X : ℝ≥0 → ℕ → Ω → FiniteMeasure ℝ}
    (hx : ∀ s ≤ T, CapFormulas D s U c H (X s) (V.test W s)
      (fun φ => sourceValue ξ s (V.test W s φ) R)) :
    ∀ s ≤ T, ∀ᵐ ω ∂P, ∀ᵐ x ∂(stateProcess (capTime D hu hb) T X s ω).toMeasure, x ∈ V.V := by
  intro s hs
  have hz : sourceValue ξ s (V.test W s (oneSet V.Vᶜ)) R = 0 := by
    rw [V.outside_test W,source_value_zero]
  have hy := (V.supported D W (N := X s) (Z := fun φ => sourceValue ξ s (V.test W s φ) R)
    hz (hx s hs) (ae_of_all _ fun _ _ => le_rfl) (capTime D hu hb)).2
  simp only [stateProcess,min_eq_left hs]
  exact hy.mono fun _ h => h.2

theorem killed_finite_source_outside
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {T : ℝ≥0} (V : Unified.Theory10.Window)
    (W : Measure Traj) [IsProbabilityMeasure W]
    (bm : IsBrownianReal (fun (t : ℝ≥0) (w : Traj) => w t) W)
    (ξ : Ω → FiniteMeasure ℝ) (R : MildSource F P T) (ω : Ω) (r : ℝ) :
    ∀ᵐ x ∂(volume : Measure ℝ), x ∉ V.V →
      sourceField (V.initial W ξ) (V.source W) (V.impulse W) R ω (r,x) = 0 := by
  induction R with
  | empty => exact killed_mass_outside V W bm (ξ ω) r
  | density R q hq ih =>
    filter_upwards [ih,killed_source_outside V W bm q ω r] with x h1 h2 hn
    simp only [sourceField,Pi.add_apply,h1 hn,h2 hn,zero_add]
  | inserted R I ih =>
    have e := ae_all_iff.mpr fun i =>
      killed_mass_outside V W bm (I.mass i ω) (r - (I.time i ω).untopA)
    filter_upwards [ih,e] with x h1 h2 hn
    rw [sourceField,beforeInput,h1 hn,zero_add]
    apply Finset.sum_eq_zero
    intro i _
    split
    · exact h2 i hn
    rfl

theorem killed_full_field_support
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} (D : MarkedPRM a P F) {U : Set ℝ}
    (hu : MeasurableSet U) (hb : Bornology.IsBounded U) {T : ℝ≥0}
    (V : Unified.Theory10.Window) (W : Measure Traj) [IsProbabilityMeasure W]
    (bm : IsBrownianReal (fun (t : ℝ≥0) (w : Traj) => w t) W)
    (ξ : Ω → FiniteMeasure ℝ) (R : MildSource F P T)
    {c u : ℝ≥0 → Ω → ℝ → ℝ} {L : ℝ}
    (pc : PredictableField F c) (hL : 0 ≤ L)
    (hbound : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ,
      0 ≤ c p.1 ω p.2 ∧ c p.1 ω p.2 ≤ L ∧ (p.2 ∉ U → c p.1 ω p.2 = 0))
    (h : HorizonFull D (V.pathDensity W bm).heat T univ c u
      (sourceField (V.initial W ξ) (V.source W) (V.impulse W) R)) :
    ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, p.2 ∉ V.V → u p.1 ω p.2 = 0 := by
  obtain ⟨d,hd,_,he⟩ := bounded_coefficient_version hu pc hL hbound
  have hw := full_horizon_transport D hu hb (window_heat_restricts V W bm) pc hd he h
  obtain ⟨X,hx,ex⟩ := hw.2.2 T le_rfl
  have hout := outside_killed_jump D hu hb V W bm hd hw.1 hw.2.1 hx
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
    filter_upwards [hr,hx',killed_finite_source_outside V W bm ξ R ω r] with x h1 h2 h3
    apply or_iff_not_imp_left.mpr
    intro hn
    rw [h1,h3 hn,h2 hn,zero_add]
  rw [← real_time_strip T] at hst
  have hm : Measurable (Prod.map NNReal.toReal (id : ℝ → ℝ)) := by fun_prop
  filter_upwards [ae_of_ae_map hm.aemeasurable hst] with p hp hn
  simpa [Prod.map,slice] using hp.resolve_left hn

theorem killed_removal_supported
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} (D : MarkedPRM a P F) {U : Set ℝ}
    (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {T : ℝ≥0} {c : ℝ≥0 → Ω → ℝ → ℝ} {L : ℝ}
    (pc : PredictableField F c) (hL : 0 ≤ L)
    (hbound : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ,
      0 ≤ c p.1 ω p.2 ∧ c p.1 ω p.2 ≤ L ∧ (p.2 ∉ U → c p.1 ω p.2 = 0))
    {H : ℕ → ℝ≥0 → Ω → ℝ → ℝ} {X : ℝ≥0 → ℕ → Ω → FiniteMeasure ℝ}
    {ξ : Ω → FiniteMeasure ℝ} (hξ : Measurable[F 0] ξ) (R : MildSource F P T)
    (V : Unified.Theory10.Window) (W : Measure Traj) [IsProbabilityMeasure W]
    (bm : IsBrownianReal (fun (t : ℝ≥0) (w : Traj) => w t) W)
    (h : ∀ i : ℕ, HorizonCap D (V.pathDensity W bm).heat T U (i+1 : ℝ) c (H i)
      (sourceField (V.initial W ξ) (V.source W) (V.impulse W) R))
    (hx : ∀ s ≤ T, CapFormulas D s U c H (X s) ((V.test W) s)
      (fun φ => sourceValue ξ s ((V.test W) s φ) R)) :
    StableRemoval D hu hb (V.pathDensity W bm).heat T c H X
      (sourceField (V.initial W ξ) (V.source W) (V.impulse W) R)
      (V.test W) (fun s φ => sourceValue ξ s ((V.test W) s φ) R) ∧
    (∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, p.2 ∉ V.V → patch (capTime D hu hb) H p.1 ω p.2 = 0) ∧
    ∀ s ≤ T, ∀ᵐ ω ∂P, ∀ᵐ x ∂(stateProcess (capTime D hu hb) T X s ω).toMeasure, x ∈ V.V := by
  have hf := killed_finite_source_removal D hu hb pc hL hbound hξ R V W bm h hx
  have hw := hf.2.2.2.1
  exact ⟨hf,killed_full_field_support D hu hb V W bm ξ R pc hL hbound
    ⟨hw.1,hw.2.1,hw.2.2 T le_rfl⟩,killed_patched_state_support D hu hb V W ξ R hx⟩

end SHEUnified.R2

