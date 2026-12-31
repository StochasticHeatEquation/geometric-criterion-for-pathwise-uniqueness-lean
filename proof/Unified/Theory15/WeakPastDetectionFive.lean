import Unified.Theory15.WeakPastDetectionGiven
import Unified.Theory15.WeakPastDetectionActual

/-! Sharp input list for the given measure. At the support step we use
only the five specified weights, one half-step eigenrelation and the
drift proved from local survival at the actual small dyadic ratio. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified CriticalGeometry
open scoped NNReal ENNReal Topology

noncomputable section
namespace Unified.Theory15
universe v
local notation "FM" => FiniteMeasure ℝ

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {μ : FM} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {K : ℝ≥0 → Kernel FM FM} {α γ T : ℝ}
    {Φ : FM → ℝ} {B : Ω → Measure ℝ} {ρ D θ β L A : ℝ}

open SHEClosed.Joint

set_option maxHeartbeats 2400000 in
theorem boundary_half_support_of_five_version (sol : BoundaryPower P F μ X u K α γ)
    (ht : 0 < T) (hp : 0 < ρ) (hr : ρ < 1/2)
    (mf : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (low : positiveBoxes Φ) (hθ : 0 < θ) (reg : spectralHolder Φ D θ)
    (hw : fiveWeights K (scaling α γ) ρ A)
    (ev : ∀ ν, unitQ K (scaling α γ) (1/2) Φ ν = (1/2:ℝ)^ρ * Φ ν)
    (hl : 0 < L) (hb : 0 < β) (sb : β < 1)
    (dy : ∃ d : ℕ, 1 ≤ d ∧ β = (1/2:ℝ)^d)
    (drift : ∀ ν, ¬ hitBox L ν → unitQ K (scaling α γ) β (wide 128) ν ≤
      (β * Real.sqrt β) * wide 128 ν)
    (lim : boundaryLimit P F Φ X (scaling α γ) ρ ht B) :
    ∀ᵐ w ∂P, (B w).support = recoveredBoundary X T w ∧
      ∀ f : ℝ → ℝ≥0, Continuous f →
        (X T.toNNReal w : Measure ℝ) = Paths.densityMeasure f →
        (B w).support = frontier {x | f x = 0} := by
  obtain ⟨actual,path,_,mean,tr,left⟩ := weak_dyadic_data sol ht
  let k := scaling α γ
  have sc : zoomKernel K k := Local17.Physical.actual_scaling actual
  have mb : Measurable B := lim.1.mono (iSup_le fun n => (dyadicInfo F ht).le n) le_rfl
  let d := boundarySequence Φ X k ρ T
  have vague : ∀ᵐ w ∂P, IsLocallyFiniteMeasure (B w) ∧
      (∀ n, IsLocallyFiniteMeasure (volume.withDensity (d n w))) ∧
      vagueOn (fun n => volume.withDensity (d n w)) (B w) := by
    filter_upwards [lim.2.2] with w v'
    exact ⟨lim.2.1 w, dyadicFinite dom ht X k ρ w, v'.2⟩
  obtain ⟨C, hc, he⟩ := geometry_hit_estimates actual
  have est : Theory15.BoundaryEstimates K k ρ A C β L :=
    ⟨⟨hp,hr⟩, ⟨hw.1,hc.le⟩, ⟨hb,sb⟩, dy, hl, he.2.1, hw.2.1, drift⟩
  have eq := weak_fixed_density sol ht
  let Γ := Theory15.recoveredBoundary X T
  have law : hitLaw P F (unitHit K) X k ht Γ :=
    hitFromState path.adapted ht left tr sc (fun w =>
      (Shift.recoveredProfile (X T.toNNReal w)).continuous) eq
  have steps := fromFiveWeights path.adapted path.initial mean tr sc hw T
  have miss := (fourToProfiles (powersToFour ht (stepsToPowers path steps))).2
  have each (a b c e : ℚ) : ∀ᵐ w ∂P, (a:ℝ) < b → (b:ℝ) < c → (c:ℝ) < e →
      ((Γ w ∩ Icc (b:ℝ) c).Nonempty → 0 < B w (Ioo (a:ℝ) e)) ∧
      (Γ w ∩ Ioo (a:ℝ) e = ∅ → B w (Ioo (b:ℝ) c) = 0) := by
    by_cases h : (a:ℝ) < b ∧ (b:ℝ) < c ∧ (c:ℝ) < e
    · have pos : ∀ᵐ w ∂P, (Γ w ∩ Icc (b:ℝ) c).Nonempty → 0 < B w (Ioo (a:ℝ) e) := by
        by_cases hμ : μ = 0
        · have hz := (weak_boundary_zoomBounds sol ht est b c).2 hμ
          filter_upwards [hz] with w hw'
          simp [Γ,hw']
        exact Theory02.weak_local_mass_on_hit sol hμ ht hp hr mf dom low hθ reg hw
          ev lim est h.1 h.2.1.le h.2.2
      have tail := tailByHit path mf dom he law miss h.1 h.2.1 h.2.2
      filter_upwards [pos, missFromTail vague mb tail] with w p q _ _ _
      exact ⟨p,q⟩
    exact ae_of_all _ fun _ ab bc ce => (h ⟨ab,bc,ce⟩).elim
  filter_upwards [eq, ae_all_iff.mpr fun a => ae_all_iff.mpr fun b =>
    ae_all_iff.mpr fun c => ae_all_iff.mpr fun e => each a b c e] with w hx both
  have supp : (B w).support = Γ w := nestedSupport (B w) isClosed_frontier both
  refine ⟨supp, ?_⟩
  intro g cg hg
  have uniq := Paths.density_unique (Shift.recoveredProfile (X T.toNNReal w)).continuous
    cg (hx.symm.trans hg)
  rw [supp]
  unfold Γ Theory15.recoveredBoundary
  simp only [uniq, NNReal.coe_eq_zero]


set_option maxHeartbeats 1600000 in
/-- Given an arbitrary version B, no regularity of the random map B
and no conditional hit law are imposed. -/
theorem given_boundary_half_support_law
    (sol : BoundaryPower P F μ X u K α γ)
    (ht : 0 < T) (hp : 0 < ρ) (hr : ρ < 1/2)
    (mf : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (low : positiveBoxes Φ) (hθ : 0 < θ) (reg : spectralHolder Φ D θ)
    (hw : fiveWeights K (scaling α γ) ρ A)
    (ev : ∀ ν, unitQ K (scaling α γ) (1/2) Φ ν = (1/2:ℝ)^ρ * Φ ν)
    (hb : β ∈ Ioc (0:ℝ) (1/1024)) (dy : ∃ d : ℕ, 1 ≤ d ∧ β = (1/2:ℝ)^d)
    (surv : Local17.Physical.localSurvival K (scaling α γ) β)
    (lim : ∀ᵐ w ∂P, IsLocallyFiniteMeasure (B w) ∧
      realVague (fun n : ℕ => volume.withDensity
        (boundaryDensity Φ X (scaling α γ) ρ T (T * (1/2:ℝ)^n) w)) (B w)) :
    Measurable[beforeTerminal F T] B ∧ Measurable B ∧ IsProbabilityMeasure (P.map B) ∧
    (∀ᵐ w ∂P, (B w).support = recoveredBoundary X T w ∧
      B w (recoveredBoundary X T w)ᶜ = 0 ∧ (B w = 0 ↔ recoveredBoundary X T w = ∅) ∧
      (∀ U : Set ℝ, IsOpen U → (0 < B w U ↔ (recoveredBoundary X T w ∩ U).Nonempty)) ∧
      ∀ f : ℝ → ℝ≥0, Continuous f →
        (X T.toNNReal w : Measure ℝ) = Paths.densityMeasure f →
        (B w).support = frontier {z | f z = 0}) ∧
    ∀ U : Set ℝ, IsOpen U →
      MeasurableSet[beforeTerminal F T] {w | 0 < B w U} ∧
      (P.map B) {ν | 0 < ν U} = K T.toNNReal μ (openBoundaryTest U) ∧
      ∀ s : ℝ, 0 ≤ s → s ≤ T →
        P[({w | 0 < B w U} : Set Ω).indicator (fun _ => (1:ℝ)) | F (T-s).toNNReal] =ᵐ[P]
          fun w => (K s.toNNReal (X (T-s).toNNReal w)).real (openBoundaryTest U) := by
  obtain ⟨pre,mb,pr,_⟩ := given_dyadic_limit_past sol ht mf dom lim
  obtain ⟨actual,path,_⟩ := weak_dyadic_data sol ht
  obtain ⟨L,hl,off⟩ := Local17.Physical.boundary_drift_of_local_survival actual hb surv
  obtain ⟨V,hV,same⟩ := SHEUnified.K4.dyadic_boundary_version path ht mf dom lim
  have hv := boundary_half_support_of_five_version sol ht hp hr mf dom low hθ reg hw ev
    hl hb.1 (by linarith [hb.2]) dy (fun ν hn => off ν fun h => hn ⟨h.2,h.1⟩) hV
  have supp : ∀ᵐ w ∂P, (B w).support = recoveredBoundary X T w := by
    filter_upwards [same,hv] with w e h
    rw [e]
    exact h.1
  refine ⟨pre,mb,pr,?_,?_⟩
  · filter_upwards [same,hv] with w e h
    rw [e]
    refine ⟨h.1,?_,?_,fun U hu => open_mass_test h.1 hu,h.2⟩
    · rw [← h.1]
      exact Measure.measure_compl_support
    · rw [← h.1]
      exact Measure.support_eq_empty_iff.symm
  · intro U hu
    have meas : MeasurableSet {ν : Measure ℝ | 0 < ν U} :=
      measurableSet_lt measurable_const (Measure.measurable_coe hu.measurableSet)
    exact ⟨pre meas,given_open_probability sol ht mb supp U hu,
      given_open_conditional sol ht supp U hu⟩

end Unified.Theory15
end

#check @Unified.Theory15.boundary_half_support_of_five_version
#print axioms Unified.Theory15.boundary_half_support_of_five_version
#check @Unified.Theory15.given_boundary_half_support_law
#print axioms Unified.Theory15.given_boundary_half_support_law
