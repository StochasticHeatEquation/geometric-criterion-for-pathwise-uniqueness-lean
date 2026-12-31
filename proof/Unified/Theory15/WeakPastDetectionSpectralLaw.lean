import Unified.Theory15.WeakPastDetectionOff
import Unified.Theory15.WeakPastDetectionFour

/-! The input here is the actual supplied spectral function and the
original given measure B. There is no hypothesis on its measurability,
its law, the four wider weights, a dyadic drift bound or a coupling. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local17.Physical
open Unified.Theory15
universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {μ : FM} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {K : Law} {α γ T b ρ D θ : ℝ} {Φ : FM → ℝ} {B : Ω → Measure ℝ}

set_option maxHeartbeats 3000000 in
theorem given_spectral_boundary_law (sol : BoundaryPower P F μ X u K α γ) (ht : 0 < T)
    (hp : ρ ∈ Ioc (0:ℝ) (1/2))
    (mf : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide ν)
    (low : positiveBoxes Φ) (hθ : 0 < θ) (reg : spectralHolder Φ D θ)
    (eig : ∀ s ∈ Ioc (0:ℝ) 1, ∀ ν, readQ K focus (powerIndex α γ) s Φ ν = s^ρ * Φ ν)
    (lim : ∀ᵐ w ∂P, IsLocallyFiniteMeasure (B w) ∧
      CriticalGeometry.realVague (fun n : ℕ => volume.withDensity
        (CriticalGeometry.boundaryDensity Φ X (powerIndex α γ) ρ T (T * (1/2:ℝ)^n) w)) (B w)) :
    boundaryMeasuredLaw P F K μ X T B := by
  obtain ⟨actual,path,_⟩ := weak_dyadic_data sol ht
  have ep : ρ ∈ Icc (0:ℝ) (1/2) := ⟨hp.1.le,hp.2⟩
  have hr := (boundary_strict_of_given_eigenfunction actual ep mf dom low eig).1
  obtain ⟨A,hw⟩ := actual_boundary_five_weights actual ep mf dom low eig
  obtain ⟨b,hb,dy,L,hl,off⟩ := actual_boundary_dyadic_off actual
  obtain ⟨pre,mb,pr,_⟩ := given_dyadic_limit_past sol ht mf dom lim
  obtain ⟨V,hV,same⟩ := SHEUnified.K4.dyadic_boundary_version path ht mf dom lim
  have hv := boundary_half_support_of_five_version sol ht hp.1 hr mf dom low hθ reg hw
    (eig (1/2) ⟨by norm_num,by norm_num⟩) hl hb.1 (by linarith [hb.2]) dy off hV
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
    exact ⟨pre (measurable_positive_mass hu),given_open_probability sol ht mb supp U hu,
      supplied_open_mass_probability_pos_iff sol ht pre supp U hu,
      given_open_conditional sol ht supp U hu,given_open_conditional_pos_iff sol ht supp U hu⟩

/-- The original support equality, simultaneously for all continuous
density reads of this very terminal measure, for the given limit. -/
theorem given_spectral_boundary_support (sol : BoundaryPower P F μ X u K α γ) (ht : 0 < T)
    (hp : ρ ∈ Ioc (0:ℝ) (1/2))
    (mf : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide ν)
    (low : positiveBoxes Φ) (hθ : 0 < θ) (reg : spectralHolder Φ D θ)
    (eig : ∀ s ∈ Ioc (0:ℝ) 1, ∀ ν, readQ K focus (powerIndex α γ) s Φ ν = s^ρ * Φ ν)
    (lim : ∀ᵐ w ∂P, IsLocallyFiniteMeasure (B w) ∧
      CriticalGeometry.realVague (fun n : ℕ => volume.withDensity
        (CriticalGeometry.boundaryDensity Φ X (powerIndex α γ) ρ T (T * (1/2:ℝ)^n) w)) (B w)) :
    ∀ᵐ w ∂P, (B w).support = recoveredBoundary X T w ∧
      ∀ f : ℝ → ℝ≥0, Continuous f →
        (X T.toNNReal w : Measure ℝ) = Paths.densityMeasure f →
          (B w).support = frontier {z | f z = 0} := by
  have law := given_spectral_boundary_law sol ht hp mf dom low hθ reg eig lim
  filter_upwards [law.2.2.2.1] with w h
  exact ⟨h.1,h.2.2.2.2⟩

/-- Existence of a dyadic limit and the conditional law for every
other supplied version, all for one fixed given eigenfunction. -/
theorem given_spectral_dyadic_and_support (sol : BoundaryPower P F μ X u K α γ)
    (ht : 0 < T) (hp : ρ ∈ Ioc (0:ℝ) (1/2))
    (mf : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide ν)
    (low : positiveBoxes Φ) (hθ : 0 < θ) (reg : spectralHolder Φ D θ)
    (eig : ∀ s ∈ Ioc (0:ℝ) 1, ∀ ν, readQ K focus (powerIndex α γ) s Φ ν = s^ρ * Φ ν) :
    let k := powerIndex α γ
    ∃ B : Ω → Measure ℝ, (∀ w, IsLocallyFiniteMeasure (B w)) ∧
      (∀ᵐ w ∂P, CriticalGeometry.realVague (fun n : ℕ => volume.withDensity
        (CriticalGeometry.boundaryDensity Φ X k ρ T (T * (1/2:ℝ)^n) w)) (B w)) ∧
      boundaryMeasuredLaw P F K μ X T B ∧
      ∀ B' : Ω → Measure ℝ, (∀ᵐ w ∂P, IsLocallyFiniteMeasure (B' w) ∧
        CriticalGeometry.realVague (fun n : ℕ => volume.withDensity
          (CriticalGeometry.boundaryDensity Φ X k ρ T (T * (1/2:ℝ)^n) w)) (B' w)) →
        B =ᵐ[P] B' ∧ P.map B = P.map B' ∧ boundaryMeasuredLaw P F K μ X T B' := by
  obtain ⟨B,_,_,fin,both⟩ := dyadic_boundary_measure_limit_half sol ht mf dom
    (eig (1/2) ⟨by norm_num,by norm_num⟩)
  have lim := both.mono (fun w h => And.intro (fin w) h.1)
  have law := given_spectral_boundary_law sol ht hp mf dom low hθ reg eig lim
  refine ⟨B,fin,both.mono (fun _ h => h.1),law,?_⟩
  intro B' lim'
  have same := (given_dyadic_limit_past sol ht mf dom lim).2.2.2 B' lim'
  exact ⟨same.1,same.2,given_spectral_boundary_law sol ht hp mf dom low hθ reg eig lim'⟩

set_option maxHeartbeats 2800000 in
/-- Construction path only. The two residual extraction hypotheses are
displayed separately from the given-function statements above. -/
theorem actual_dyadic_and_support (sol : BoundaryPower P F μ X u K α γ) (ht : 0 < T)
    (hb : b ∈ Ioc (0:ℝ) (1/1024))
    (surv : localSurvival K (powerIndex α γ) b)
    (sm : testSmoothing (transition K (powerIndex α γ) b) (1/8)) :
    let k := powerIndex α γ
    let r := radius (transition K k b)
    let ρ := Real.log r / Real.log b
    Real.sqrt b < r ∧ ρ ∈ Ioo (0:ℝ) (1/2) ∧ b ^ ρ = r ∧
    ∃ Φ : FM → ℝ, Measurable Φ ∧ @Measurable FM ℝ (borel FM) inferInstance Φ ∧ Φ 0 = 0 ∧
      (∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide ν) ∧ (∀ ν, ν ≠ 0 → 0 < Φ ν) ∧
      (⨆ ν : State, Φ ν.val / wide ν.val) = 1 ∧ positiveBoxes Φ ∧
      (∃ D, 0 ≤ D ∧ spectralHolder Φ D (1/8)) ∧
      (∀ s ∈ Ioc (0:ℝ) 1, ∀ ν, readQ K focus k s Φ ν = s ^ ρ * Φ ν) ∧
      ∃ B : Ω → Measure ℝ, (∀ w, IsLocallyFiniteMeasure (B w)) ∧
        (∀ᵐ w ∂P, CriticalGeometry.realVague (fun n : ℕ => volume.withDensity
          (CriticalGeometry.boundaryDensity Φ X k ρ T (T * (1/2:ℝ)^n) w)) (B w)) ∧
        boundaryMeasuredLaw P F K μ X T B ∧
        ∀ B' : Ω → Measure ℝ, (∀ᵐ w ∂P, IsLocallyFiniteMeasure (B' w) ∧
          CriticalGeometry.realVague (fun n : ℕ => volume.withDensity
            (CriticalGeometry.boundaryDensity Φ X k ρ T (T * (1/2:ℝ)^n) w)) (B' w)) →
          B =ᵐ[P] B' ∧ P.map B = P.map B' ∧ boundaryMeasuredLaw P F K μ X T B' := by
  obtain ⟨strict,hp,eq,_,Φ,mf,bf,z,dom,p,norm,low,holder,eig,_⟩ :=
    actual_boundary_measure_four sol ht hb surv sm
  refine ⟨strict,hp,eq,Φ,mf,bf,z,dom,p,norm,low,holder,eig,?_⟩
  obtain ⟨D,_,reg⟩ := holder
  exact given_spectral_dyadic_and_support sol ht ⟨hp.1,hp.2.le⟩ mf dom low
    (by norm_num : (0:ℝ)<1/8) reg eig

end Unified.Local17.Physical
end

#check @Unified.Local17.Physical.given_spectral_boundary_law
#print axioms Unified.Local17.Physical.given_spectral_boundary_law
#check @Unified.Local17.Physical.given_spectral_boundary_support
#print axioms Unified.Local17.Physical.given_spectral_boundary_support
#check @Unified.Local17.Physical.given_spectral_dyadic_and_support
#print axioms Unified.Local17.Physical.given_spectral_dyadic_and_support
#check @Unified.Local17.Physical.actual_dyadic_and_support
#print axioms Unified.Local17.Physical.actual_dyadic_and_support
