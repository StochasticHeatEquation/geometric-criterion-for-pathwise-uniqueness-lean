import Unified.Theory15.WeakPastDetectionTests
import Unified.Theory15.WeakPastDetectionSpectralLaw

/-! Actual power kernels. The first input concerns a weak ordered pair
at the single lag 1-b. The second involves only two compactly supported
starts and a bounded cost. Neither input mentions a spectral radius,
eigenfunction, limiting boundary measure or its support. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local17.Physical
open Unified.Theory15
universe u v
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {μ : FM} {X : Paths.Process Ω} {u₀ : Paths.Field Ω}
    {i : Option Stable.Index} {γ T b : ℝ}

set_option maxHeartbeats 3500000 in
theorem ordered_boundary_dyadic_and_support (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1)
    (sol : BoundaryPower P F μ X u₀ (orderedKernel.{v} i hg) (orderedAlpha i) γ)
    (ht : 0 < T) (hb : b ∈ Ioc (0:ℝ) (1/1024))
    (survival : boundaryWindowPairs.{u} i γ b)
    (compactLaw : boundaryCompactTransport (orderedKernel.{v} i hg)
      (powerIndex (orderedAlpha i) γ) b) :
    let K := orderedKernel.{v} i hg
    let k := powerIndex (orderedAlpha i) γ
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
  have bi : b ∈ Ioo (0:ℝ) 1 := ⟨hb.1,by linarith [hb.2]⟩
  exact actual_dyadic_and_support sol ht hb (boundary_local_survival hg bi survival)
    (boundary_ordered_test_smoothing hg bi compactLaw)

end Unified.Local17.Physical
end

#check @Unified.Local17.Physical.ordered_boundary_dyadic_and_support
#print axioms Unified.Local17.Physical.ordered_boundary_dyadic_and_support
