import Unified.Theory15.WeakPastDetectionRadius
import Unified.Theory15.WeakPastDetectionFive

/-! Support and conditional laws for a supplied version B of the actual
dyadic limit. Keep strictness and the five weight estimates explicit.
The chosen eigenfunction has Holder regularity for every restart scale. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology

noncomputable section
namespace Unified.Local17.Physical
open Unified.Theory15
universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {μ : FM} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {K : Law} {α γ T b : ℝ}

theorem boundary_strict_exponent {r : ℝ}
    (hb : b ∈ Ioo (0:ℝ) 1) (hr : Real.sqrt b < r) :
    Real.log r / Real.log b < 1/2 := by
  rw [Real.sqrt_eq_rpow] at hr
  have le := Real.log_lt_log (Real.rpow_pos_of_pos hb.1 (1/2)) hr
  rw [Real.log_rpow hb.1] at le
  exact (div_lt_iff_of_neg (Real.log_neg hb.1 hb.2)).mpr le

set_option maxHeartbeats 3000000 in
/-- Existence of the original dyadic measure and identification of
every version, for any finite deterministic start. Strictness and five
weights enter only after the convergence and normalization statement. -/
theorem actual_given_boundary
    (sol : BoundaryPower P F μ X u K α γ) (ht : 0 < T)
    (hb : b ∈ Ioc (0:ℝ) (1/1024))
    (dy : ∃ d : ℕ, 1 ≤ d ∧ b = (1/2:ℝ)^d)
    (surv : localSurvival K (powerIndex α γ) b)
    (sm : testSmoothing (transition K (powerIndex α γ) b) (1/8)) :
    let k := powerIndex α γ
    let r := radius (transition K k b)
    let ρ := Real.log r / Real.log b
    ρ ∈ Ioc (0:ℝ) (1/2) ∧ b ^ ρ = r ∧
    ∃ Φ : FM → ℝ, Measurable Φ ∧ @Measurable FM ℝ (borel FM) inferInstance Φ ∧ Φ 0 = 0 ∧
      (∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide ν) ∧ (∀ ν, ν ≠ 0 → 0 < Φ ν) ∧
      (⨆ ν : State, Φ ν.val / wide ν.val) = 1 ∧ positiveBoxes Φ ∧
      (∃ D, 0 ≤ D ∧ spectralHolder Φ D (1/8)) ∧
      (∀ s ∈ Ioc (0:ℝ) 1, ∀ ν, readQ K focus k s Φ ν = s ^ ρ * Φ ν) ∧
      (∃ B : Ω → Measure ℝ, Measurable[beforeTerminal F T] B ∧
        (∀ w, IsLocallyFiniteMeasure (B w)) ∧
        ∀ᵐ w ∂P, CriticalGeometry.realVague (fun n : ℕ => volume.withDensity
          (CriticalGeometry.boundaryDensity Φ X k ρ T (T * (1/2:ℝ)^n) w)) (B w)) ∧
      ∀ B : Ω → Measure ℝ, (∀ᵐ w ∂P, IsLocallyFiniteMeasure (B w) ∧
        CriticalGeometry.realVague (fun n : ℕ => volume.withDensity
          (CriticalGeometry.boundaryDensity Φ X k ρ T (T * (1/2:ℝ)^n) w)) (B w)) →
        Real.sqrt b < r → (∃ A, CriticalGeometry.fiveWeights K k ρ A) →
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
  obtain ⟨hp,eq,Φ,mf,bf,z,dom,p,norm,low,holder,eig,V,pre,_,_,fin,lim,_⟩ :=
    actual_dyadic_limit sol ht hb surv sm
  refine ⟨hp,eq,Φ,mf,bf,z,dom,p,norm,low,holder,eig,⟨V,pre,fin,lim⟩,?_⟩
  rintro B hv hr ⟨A,weights⟩
  obtain ⟨D,_,reg⟩ := holder
  have hρ := boundary_strict_exponent ⟨hb.1,by linarith [hb.2]⟩ hr
  exact given_boundary_half_support_law sol ht hp.1 hρ mf dom low (by norm_num : (0:ℝ)<1/8)
    reg weights (eig (1/2) ⟨by norm_num,by norm_num⟩) hb dy surv hv

end Unified.Local17.Physical
end

#check @Unified.Local17.Physical.boundary_strict_exponent
#print axioms Unified.Local17.Physical.boundary_strict_exponent
#check @Unified.Local17.Physical.actual_given_boundary
#print axioms Unified.Local17.Physical.actual_given_boundary
