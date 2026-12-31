import Unified.Theory15.WeakPastDetectionRead
import Unified.Theory15.WeakPastDetectionSupport

/-! The distribution below is the probability law of the supplied random
measure. Its samples are locally finite and need not have unit mass.
Every comparison is for the same X, B, T and the recovered terminal state.
The a.s. support statement is first converted to an identity for all
open sets on one event, then to probability and conditional identities. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified CriticalGeometry
open scoped NNReal ENNReal Topology

noncomputable section
namespace Unified.Theory15
universe v
local notation "FM" => FiniteMeasure ℝ

theorem measure_open_pos_iff_boundary_hit {ν : Measure ℝ} {Γ : Set ℝ}
    (supp : ν.support = Γ) (U : Set ℝ) (hu : IsOpen U) :
    0 < ν U ↔ (Γ ∩ U).Nonempty := by
  rw [← supp]
  constructor
  · intro pos
    obtain ⟨x,hU,hx⟩ := Measure.nonempty_inter_support_of_pos pos
    exact ⟨x,hx,hU⟩
  · rintro ⟨x,hx,hU⟩
    exact (Measure.mem_support_iff_forall (μ := ν) x).mp hx U (hu.mem_nhds hU)

theorem measurable_positive_mass {U : Set ℝ} (hu : IsOpen U) :
    MeasurableSet {ν : Measure ℝ | 0 < ν U} :=
  measurableSet_lt measurable_const (Measure.measurable_coe hu.measurableSet)

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {T : ℝ} {B B' : Ω → Measure ℝ}

/-- No measurability of either candidate is used for uniqueness. -/
theorem random_realVague_unique {Y : ℕ → Ω → Measure ℝ}
    (lim : ∀ᵐ w ∂P, IsLocallyFiniteMeasure (B w) ∧ realVague (fun n => Y n w) (B w))
    (lim' : ∀ᵐ w ∂P, IsLocallyFiniteMeasure (B' w) ∧ realVague (fun n => Y n w) (B' w)) :
    B =ᵐ[P] B' ∧ P.map B = P.map B' := by
  suffices h : B =ᵐ[P] B' from ⟨h,Measure.map_congr h⟩
  filter_upwards [lim,lim'] with w hw hw'
  let := hw.1
  let := hw'.1
  exact Measure.ext_of_integral_eq_on_compactlySupported
    (fun g => tendsto_nhds_unique (hw.2 g) (hw'.2 g))

variable [F.IsComplete P]

theorem measurable_beforeTerminal_of_ae_eq_set (ht : 0 < T) {A E : Set Ω}
    (ma : MeasurableSet[beforeTerminal F T] A) (eq : A =ᵐ[P] E) :
    MeasurableSet[beforeTerminal F T] E := by
  have inc : F 0 ≤ beforeTerminal F T :=
    le_iSup_of_le 0 (le_iSup_of_le (Real.toNNReal_pos.mpr ht) le_rfl)
  rw [← symmDiff_symmDiff_cancel_left A E]
  exact ma.symmDiff (inc _ (Filtration.IsComplete.measurableSet_of_null
    (measure_symmDiff_eq_zero_iff.mpr eq) 0))

theorem measurable_beforeTerminal_of_ae_eq_measure (ht : 0 < T)
    (mb' : Measurable[beforeTerminal F T] B') (eq : B =ᵐ[P] B') :
    Measurable[beforeTerminal F T] B := by
  intro A ma
  refine measurable_beforeTerminal_of_ae_eq_set (P := P) ht (mb' ma) ?_
  filter_upwards [eq] with w hw
  change B' w ∈ A ↔ B w ∈ A
  rw [hw]

variable [IsProbabilityMeasure P] [F.IsRightContinuous]
    {μ : FM} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {K : ℝ≥0 → Kernel FM FM} {α γ k ρ D θ β L : ℝ} {Φ : FM → ℝ}

open SHEClosed.Joint

/-- An arbitrary version of the actual dyadic limit inherits past
measurability. Its distribution is the unique pushforward obtained from
any a.s. locally finite limit of the same full sequence starting at n=0. -/
theorem supplied_dyadic_limit_law (sol : BoundaryPower P F μ X u K α γ) (ht : 0 < T)
    (mf : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (lim : ∀ᵐ w ∂P, IsLocallyFiniteMeasure (B w) ∧
      realVague (fun n : ℕ => volume.withDensity
        (boundaryDensity Φ X k ρ T (T * (1/2:ℝ)^n) w)) (B w)) :
    Measurable[beforeTerminal F T] B ∧ Measurable B ∧ IsProbabilityMeasure (P.map B) ∧
    ∀ B' : Ω → Measure ℝ, (∀ᵐ w ∂P, IsLocallyFiniteMeasure (B' w) ∧
      realVague (fun n : ℕ => volume.withDensity
        (boundaryDensity Φ X k ρ T (T * (1/2:ℝ)^n) w)) (B' w)) →
      B =ᵐ[P] B' ∧ P.map B = P.map B' := by
  have path := (weak_dyadic_data sol ht).2.1
  obtain ⟨V,hV,same⟩ := SHEUnified.K4.dyadic_boundary_version path ht mf dom lim
  have mv := hV.1
  rw [dyadicInfo_sup_eq F ht] at mv
  have pre := measurable_beforeTerminal_of_ae_eq_measure ht mv same
  have mb : Measurable B := pre.mono (beforeTerminal_le F T) le_rfl
  refine ⟨pre,mb,(Measure.isProbabilityMeasure_map_iff mb.aemeasurable).mpr
    inferInstance,?_⟩
  intro B' lim'
  exact random_realVague_unique
    (Y := fun n w => volume.withDensity (boundaryDensity Φ X k ρ T (T * (1/2:ℝ)^n) w))
    lim lim'

omit [IsProbabilityMeasure P] in
/-- The support and all open-set tests use one exceptional set. -/
theorem boundary_all_open_tests
    (supp : ∀ᵐ w ∂P, (B w).support = recoveredBoundary X T w) :
    ∀ᵐ w ∂P, (B w).support = recoveredBoundary X T w ∧
      B w (recoveredBoundary X T w)ᶜ = 0 ∧
      (B w = 0 ↔ recoveredBoundary X T w = ∅) ∧
      ∀ U : Set ℝ, IsOpen U → (0 < B w U ↔ (recoveredBoundary X T w ∩ U).Nonempty) := by
  filter_upwards [supp] with w hs
  refine ⟨hs,?_,?_,measure_open_pos_iff_boundary_hit hs⟩
  · rw [← hs]
    exact Measure.measure_compl_support
  · rw [← hs]
    exact Measure.support_eq_empty_iff.symm

omit [IsProbabilityMeasure P] [F.IsRightContinuous] in
theorem supplied_open_mass_event (ht : 0 < T) (pre : Measurable[beforeTerminal F T] B)
    (supp : ∀ᵐ w ∂P, (B w).support = recoveredBoundary X T w)
    (U : Set ℝ) (hu : IsOpen U) :
    MeasurableSet[beforeTerminal F T] {w | 0 < B w U} ∧
    MeasurableSet[beforeTerminal F T] {w | (recoveredBoundary X T w ∩ U).Nonempty} ∧
    {w | 0 < B w U} =ᵐ[P] {w | (recoveredBoundary X T w ∩ U).Nonempty} ∧
    (P.map B) {ν | 0 < ν U} = P {w | (recoveredBoundary X T w ∩ U).Nonempty} := by
  have eq : {w | 0 < B w U} =ᵐ[P] {w | (recoveredBoundary X T w ∩ U).Nonempty} :=
    supp.mono fun _ hs => measure_open_pos_iff_boundary_hit hs U hu
  have ma : MeasurableSet[beforeTerminal F T] {w | 0 < B w U} :=
    pre (measurable_positive_mass hu)
  refine ⟨ma,measurable_beforeTerminal_of_ae_eq_set ht ma eq,eq,?_⟩
  have mb : Measurable B := pre.mono (beforeTerminal_le F T) le_rfl
  exact (Measure.map_apply mb (measurable_positive_mass hu)).trans (measure_congr eq)

theorem supplied_interval_mass_probability (sol : BoundaryPower P F μ X u K α γ)
    (ht : 0 < T) (pre : Measurable[beforeTerminal F T] B)
    (supp : ∀ᵐ w ∂P, (B w).support = recoveredBoundary X T w) (x r : ℝ) :
    (P.map B) {ν | 0 < ν (Ioo (x-r) (x+r))} = K T.toNNReal μ (detects x r) := by
  have laws : ∀ t, P.map (X t) = K t μ := by
    rcases sol with ⟨W,h,rfl,rfl⟩ | ⟨δ,N,h,rfl,rfl⟩
    · exact Shift.white_from_state (Local17.Zoom.start_of_weak h)
    · exact Shift.jump_from_state (Local17.Zoom.Jump.start_of_local h)
  have mx : Measurable (X T.toNNReal) := (weak_dyadic_data sol ht).2.1.adapted.measurable
  have hit := (supplied_open_mass_event ht pre supp (Ioo (x-r) (x+r)) isOpen_Ioo).2.2.2
  rw [← laws T.toNNReal,Measure.map_apply mx (detectsMeas x r)]
  exact hit

theorem supplied_interval_mass_conditional (sol : BoundaryPower P F μ X u K α γ)
    (ht : 0 < T) (pre : Measurable[beforeTerminal F T] B)
    (supp : ∀ᵐ w ∂P, (B w).support = recoveredBoundary X T w)
    (s x : ℝ) (hs : 0 < s) (le : s ≤ T) :
    P[({w | 0 < B w (Ioo (x-Real.sqrt s) (x+Real.sqrt s))} : Set Ω).indicator
        (fun _ => (1:ℝ)) | F (T-s).toNNReal] =ᵐ[P]
      atZoom (unitHit K) X (scaling α γ) s T x := by
  obtain ⟨actual,path,_,_,tr,left⟩ := weak_dyadic_data sol ht
  have law : hitLaw P F (unitHit K) X (scaling α γ) ht (recoveredBoundary X T) :=
    hitFromState path.adapted ht left tr (Local17.Physical.actual_scaling actual)
      (fun w => (Shift.recoveredProfile (X T.toNNReal w)).continuous) (weak_fixed_density sol ht)
  let U := Ioo (x-Real.sqrt s) (x+Real.sqrt s)
  let E : Set Ω := {w | 0 < B w U}
  let A := ballHit (recoveredBoundary X T) x (Real.sqrt s)
  have eq : E =ᵐ[P] A := (supplied_open_mass_event ht pre supp U isOpen_Ioo).2.2.1
  have ind : E.indicator (fun _ => (1:ℝ)) =ᵐ[P] A.indicator (fun _ => (1:ℝ)) := by
    filter_upwards [eq] with w hw
    change w ∈ E ↔ w ∈ A at hw
    by_cases h : w ∈ E
    · rw [indicator_of_mem h,indicator_of_mem (hw.mp h)]
    · rw [indicator_of_notMem h,indicator_of_notMem (mt hw.mpr h)]
  exact (condExp_congr_ae (m := F (T-s).toNNReal) ind).trans (law.2 s x hs le)

/-- Conditional on the same half-ratio eigenrelation as the construction,
the dyadic limit exists, is measurable in the whole preterminal sigma
field, and is unique up to a.s. equality, including its distribution. -/
theorem dyadic_boundary_limit_unique_law
    (sol : BoundaryPower P F μ X u K α γ) (ht : 0 < T)
    (mf : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (ev : ∀ ν, unitQ K (scaling α γ) (1/2) Φ ν = (1/2:ℝ)^ρ * Φ ν) :
    ∃ B : Ω → Measure ℝ, Measurable[beforeTerminal F T] B ∧ Measurable B ∧
      IsProbabilityMeasure (P.map B) ∧ (∀ w, IsLocallyFiniteMeasure (B w)) ∧
      (∀ᵐ w ∂P, realVague (fun n : ℕ => volume.withDensity
        (boundaryDensity Φ X (scaling α γ) ρ T (T * (1/2:ℝ)^n) w)) (B w)) ∧
      ∀ B' : Ω → Measure ℝ, (∀ᵐ w ∂P, IsLocallyFiniteMeasure (B' w) ∧
        realVague (fun n : ℕ => volume.withDensity
          (boundaryDensity Φ X (scaling α γ) ρ T (T * (1/2:ℝ)^n) w)) (B' w)) →
        Measurable[beforeTerminal F T] B' ∧ B =ᵐ[P] B' ∧ P.map B = P.map B' := by
  obtain ⟨B,mb,pre,fin,both⟩ := dyadic_boundary_measure_limit_half sol ht mf dom ev
  rw [dyadicInfo_sup_eq F ht] at pre
  have lim := both.mono fun _ h => h.1
  refine ⟨B,pre,mb,(Measure.isProbabilityMeasure_map_iff mb.aemeasurable).mpr
    inferInstance,fin,lim,?_⟩
  intro B' lim'
  have same := random_realVague_unique (B := B) (B' := B')
    (Y := fun n w => volume.withDensity
      (boundaryDensity Φ X (scaling α γ) ρ T (T * (1/2:ℝ)^n) w))
    (lim.mono fun w h => ⟨fin w,h⟩) lim'
  exact ⟨measurable_beforeTerminal_of_ae_eq_measure ht pre same.1.symm,same⟩

set_option maxHeartbeats 1600000 in
/-- Given the spectral estimates and the a.s. dyadic limit, identify the
support, positive-mass probabilities, and conditional hit law of B.
Neither measurability of B nor a support witness is an input here. -/
theorem boundary_support_probability
    (sol : BoundaryPower P F μ X u K α γ)
    (ht : 0 < T) (hp : 0 < ρ) (hr : ρ < 1/2)
    (mf : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (low : positiveBoxes Φ) (hθ : 0 < θ) (reg : spectralHolder Φ D θ)
    (wider : ∀ d : ℝ, 128 ≤ d → ∀ p : ℝ, 1/8 ≤ p → p ≤ 3/4 →
      ∃ c : ℝ, unitWeight K (scaling α γ) ρ d p c)
    (eigen : ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ ν,
      unitQ K (scaling α γ) b Φ ν = b ^ ρ * Φ ν)
    (hl : 0 < L) (hb : 0 < β) (sb : β < 1)
    (dy : ∃ d : ℕ, 1 ≤ d ∧ β = (1/2:ℝ)^d)
    (drift : ∀ ν, ¬ hitBox L ν → unitQ K (scaling α γ) β (wide 128) ν ≤
      (β * Real.sqrt β) * wide 128 ν)
    (lim : ∀ᵐ w ∂P, IsLocallyFiniteMeasure (B w) ∧
      realVague (fun n : ℕ => volume.withDensity
        (boundaryDensity Φ X (scaling α γ) ρ T (T * (1/2:ℝ)^n) w)) (B w)) :
    Measurable[beforeTerminal F T] B ∧ Measurable B ∧ IsProbabilityMeasure (P.map B) ∧
    (∀ᵐ w ∂P, IsLocallyFiniteMeasure (B w) ∧
      (B w).support = recoveredBoundary X T w ∧ B w (recoveredBoundary X T w)ᶜ = 0 ∧
      (B w = 0 ↔ recoveredBoundary X T w = ∅) ∧
      (∀ U : Set ℝ, IsOpen U → (0 < B w U ↔ (recoveredBoundary X T w ∩ U).Nonempty)) ∧
      ∀ f : ℝ → ℝ≥0, Continuous f →
        (X T.toNNReal w : Measure ℝ) = Paths.densityMeasure f →
        (B w).support = frontier {x | f x = 0}) ∧
    (∀ U : Set ℝ, IsOpen U →
      MeasurableSet[beforeTerminal F T] {w | 0 < B w U} ∧
      MeasurableSet[beforeTerminal F T] {w | (recoveredBoundary X T w ∩ U).Nonempty} ∧
      {w | 0 < B w U} =ᵐ[P] {w | (recoveredBoundary X T w ∩ U).Nonempty} ∧
      (P.map B) {ν | 0 < ν U} = P {w | (recoveredBoundary X T w ∩ U).Nonempty}) ∧
    (∀ x r : ℝ, (P.map B) {ν | 0 < ν (Ioo (x-r) (x+r))} = K T.toNNReal μ (detects x r)) ∧
    ∀ s x : ℝ, 0 < s → s ≤ T →
      P[({w | 0 < B w (Ioo (x-Real.sqrt s) (x+Real.sqrt s))} : Set Ω).indicator
        (fun _ => (1:ℝ)) | F (T-s).toNNReal] =ᵐ[P]
        atZoom (unitHit K) X (scaling α γ) s T x := by
  obtain ⟨pre,mb,pr,_⟩ := supplied_dyadic_limit_law sol ht mf dom lim
  have iden := boundary_support_identification sol ht hp hr mf dom low hθ reg wider eigen
    hl hb sb dy drift lim
  have supp := iden.mono fun _ h => h.1
  refine ⟨pre,mb,pr,?_,supplied_open_mass_event ht pre supp,
    supplied_interval_mass_probability sol ht pre supp,
    supplied_interval_mass_conditional sol ht pre supp⟩
  filter_upwards [lim,boundary_all_open_tests supp,iden] with w h k g
  exact ⟨h.1,k.1,k.2.1,k.2.2.1,k.2.2.2,g.2⟩

end Unified.Theory15
end

#check @Unified.Theory15.measure_open_pos_iff_boundary_hit
#print axioms Unified.Theory15.measure_open_pos_iff_boundary_hit
#check @Unified.Theory15.measurable_positive_mass
#print axioms Unified.Theory15.measurable_positive_mass
#check @Unified.Theory15.random_realVague_unique
#print axioms Unified.Theory15.random_realVague_unique
#check @Unified.Theory15.measurable_beforeTerminal_of_ae_eq_set
#print axioms Unified.Theory15.measurable_beforeTerminal_of_ae_eq_set
#check @Unified.Theory15.measurable_beforeTerminal_of_ae_eq_measure
#print axioms Unified.Theory15.measurable_beforeTerminal_of_ae_eq_measure
#check @Unified.Theory15.supplied_dyadic_limit_law
#print axioms Unified.Theory15.supplied_dyadic_limit_law
#check @Unified.Theory15.boundary_all_open_tests
#print axioms Unified.Theory15.boundary_all_open_tests
#check @Unified.Theory15.supplied_open_mass_event
#print axioms Unified.Theory15.supplied_open_mass_event
#check @Unified.Theory15.supplied_interval_mass_probability
#print axioms Unified.Theory15.supplied_interval_mass_probability
#check @Unified.Theory15.supplied_interval_mass_conditional
#print axioms Unified.Theory15.supplied_interval_mass_conditional
#check @Unified.Theory15.dyadic_boundary_limit_unique_law
#print axioms Unified.Theory15.dyadic_boundary_limit_unique_law
#check @Unified.Theory15.boundary_support_probability
#print axioms Unified.Theory15.boundary_support_probability
