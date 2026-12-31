import Unified.Theory15.WeakBoundaryBoxes
import MeasureInputs

/-! The tail indexed by `halfScale` starts at T/2. Both conclusions below
concern the original sequence T, T/2, T/4, ... . The argument for reinserting
the first term and the weak-solution data are adapted from G19BoundaryMass. -/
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
    {Φ : FM → ℝ} {B : Ω → Measure ℝ} {ρ k : ℝ}

open SHEClosed.Joint

/-- Recover every stochastic input on the original basis, including zero start. -/
theorem weak_dyadic_data (sol : BoundaryPower P F μ X u K α γ) (ht : 0 < T) :
    Local17.Physical.actualLaw.{v} K α γ ∧ Paths.PathData P F α μ X u ∧
      massInput P μ X ∧ backwardHeat P F X ∧ (∀ t, Shift.Transition P F X t (K t)) ∧
      ∀ᵐ w ∂P, Tendsto (fun s => X s w) (𝓝[<] T.toNNReal) (𝓝 (X T.toNNReal w)) := by
    rcases sol with ⟨W,h,rfl,rfl⟩ | ⟨δ,N,h,rfl,rfl⟩
    · exact ⟨Local17.Physical.white_actual_law.{v} h.admissible,
        SHEClosed.Actual.Regularity.gaussian_paths h, (gaussianMassVariation h).1,
        gaussianBackwardHeat h, (Local17.Zoom.start_of_weak h).state_transition,
        (h.paths.gaussian rfl).mono fun _ hw => hw.continuousWithinAt⟩
    · exact ⟨Local17.Physical.jump_actual_law.{v} (a := δ) h.admissible,
        SHEClosed.Actual.Regularity.stable_paths h, (stableMassVariation h).1,
        stableBackwardHeat h, (Local17.Zoom.Jump.start_of_local h).state_transition,
        SHEClosed.Actual.stable_left h (Real.toNNReal_pos.mpr ht)⟩

omit [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P] in
/-- Convergence against signed compact tests and positive compact tests,
for the unshifted sequence, with the same limiting measure. -/
theorem restore_dyadic_start (ht : 0 < T) (lim : boundaryLimit P F Φ X k ρ ht B) :
    ∀ᵐ w ∂P,
      CriticalGeometry.realVague (fun n : ℕ => volume.withDensity
        (boundaryDensity Φ X k ρ T (T * (1/2:ℝ)^n) w)) (B w) ∧
      vagueOn (fun n : ℕ => volume.withDensity
        (boundaryDensity Φ X k ρ T (T * (1/2:ℝ)^n) w)) (B w) := by
  filter_upwards [lim.2.2] with w hw
  constructor
  · intro g
    apply (tendsto_add_atTop_iff_nat 1).mp
    simpa only [boundarySequence, halfScale, div_pow, one_pow, ← div_eq_mul_one_div] using hw.1 g
  · intro g cg a b off
    apply (tendsto_add_atTop_iff_nat 1).mp
    simpa only [boundarySequence, halfScale, div_pow, one_pow, ← div_eq_mul_one_div] using
      hw.2 g cg a b off

/-- Only the one-half eigen-relation is required. No lower bound, nonzero
start, terminal regularity input, mass hypothesis or prescribed limit. -/
theorem dyadic_boundary_measure_limit_half
    (sol : BoundaryPower P F μ X u K α γ) (ht : 0 < T)
    (mf : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (ev : ∀ ν, unitQ K (scaling α γ) (1/2) Φ ν = (1/2:ℝ)^ρ * Φ ν) :
    ∃ B : Ω → Measure ℝ, Measurable B ∧
      Measurable[⨆ n, dyadicInfo F ht n] B ∧ (∀ w, IsLocallyFiniteMeasure (B w)) ∧
      ∀ᵐ w ∂P,
        CriticalGeometry.realVague (fun n : ℕ => volume.withDensity
          (boundaryDensity Φ X (scaling α γ) ρ T (T * (1/2:ℝ)^n) w)) (B w) ∧
        vagueOn (fun n : ℕ => volume.withDensity
          (boundaryDensity Φ X (scaling α γ) ρ T (T * (1/2:ℝ)^n) w)) (B w) := by
  obtain ⟨actual,path,mass,mean,tr,_⟩ := weak_dyadic_data sol ht
  have sc : zoomKernel K (scaling α γ) := Local17.Physical.actual_scaling actual
  have half := halfFromEigen path.adapted path.initial mean tr sc mf dom ev T
  obtain ⟨B,lim⟩ := boundaryOfMass path mf dom ht mass half
  exact ⟨B,lim.1.mono (iSup_le fun n => (dyadicInfo F ht).le n) le_rfl,
    lim.1,lim.2.1,restore_dyadic_start ht lim⟩

/-- The existence statement with the same full-ratio spectral hypotheses and
the exact limit type consumed by SHEUnified.K4.boundary_local_test. -/
theorem dyadic_boundary_measure_limit
    (sol : BoundaryPower P F μ X u K α γ) (ht : 0 < T)
    (mf : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (eigen : ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ ν,
      unitQ K (scaling α γ) b Φ ν = b ^ ρ * Φ ν) :
    ∃ B : Ω → Measure ℝ, Measurable B ∧
      ∀ᵐ w ∂P, IsLocallyFiniteMeasure (B w) ∧
        CriticalGeometry.realVague (fun n : ℕ => volume.withDensity
          (boundaryDensity Φ X (scaling α γ) ρ T (T * (1/2:ℝ)^n) w)) (B w) := by
  obtain ⟨B,mb,_,fin,lim⟩ := dyadic_boundary_measure_limit_half sol ht mf dom
    (eigen (1/2) (by norm_num) (by norm_num))
  exact ⟨B,mb,lim.mono fun w hw => ⟨fin w,hw.1⟩⟩

end Unified.Theory15
end

#check @Unified.Theory15.weak_dyadic_data
#print axioms Unified.Theory15.weak_dyadic_data
#check @Unified.Theory15.restore_dyadic_start
#print axioms Unified.Theory15.restore_dyadic_start
#check @Unified.Theory15.dyadic_boundary_measure_limit_half
#print axioms Unified.Theory15.dyadic_boundary_measure_limit_half
#check @Unified.Theory15.dyadic_boundary_measure_limit
#print axioms Unified.Theory15.dyadic_boundary_measure_limit
