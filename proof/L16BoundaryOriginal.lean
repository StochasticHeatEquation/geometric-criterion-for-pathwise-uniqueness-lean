import L16BoundarySupport

/-! Expanded preterminal premise and both original weak equations.
The kernels here are forced by the supplied weak solutions. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified CriticalGeometry
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory15
universe v
local notation "FM" => FiniteMeasure ℝ
open SHEClosed.Joint

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {μ : FM} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {K : ℝ≥0 → Kernel FM FM} {α γ T : ℝ}
    {Φ : FM → ℝ} {B : Ω → Measure ℝ} {ρ D θ β L : ℝ}

set_option maxHeartbeats 2600000
set_option maxRecDepth 1800

theorem support_of_power_solution (sol : BoundaryPower P F μ X u K α γ)
    (ht : 0 < T) (hp : 0 < ρ) (hr : ρ < 1/2)
    (mf : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (low : positiveBoxes Φ) (hθ : 0 < θ) (reg : spectralHolder Φ D θ)
    (wider : ∀ d : ℝ, 128 ≤ d → ∀ p : ℝ, 1/8 ≤ p → p ≤ 3/4 →
      ∃ c : ℝ, unitWeight K (scaling α γ) ρ d p c)
    (eigen : ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ ν,
      unitQ K (scaling α γ) b Φ ν = b ^ ρ * Φ ν)
    (lim : ∀ᵐ w ∂P, IsLocallyFiniteMeasure (B w) ∧
      CriticalGeometry.realVague (fun n : ℕ => volume.withDensity
        (boundaryDensity Φ X (scaling α γ) ρ T (T * (1/2:ℝ)^n) w)) (B w))
    (pre : ∀ a b : ℝ, a < b →
      @NullMeasurableSet Ω (⨆ t : ℝ≥0, ⨆ _ : t < T.toNNReal, F t)
        {w | (recoveredBoundary X T w ∩ Ioo a b).Nonempty}
        (P.trim (beforeTerminal_le F T))) :
    ∀ᵐ w ∂P, (B w).support =
      frontier {x | (Shift.recoveredProfile (X T.toNNReal w) x : ℝ) = 0} :=
  (boundary_support_identification_original sol ht hp hr mf dom low hθ reg wider eigen lim pre).mono
    (fun _ h => h.1)

theorem boundary_support_gaussian {W : WhiteNoise P F}
    (sol : Gaussian.WeakSolution W γ μ X u)
    (ht : 0 < T) (hp : 0 < ρ) (hr : ρ < 1/2)
    (mf : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (low : positiveBoxes Φ) (hθ : 0 < θ) (reg : spectralHolder Φ D θ)
    (wider : ∀ d : ℝ, 128 ≤ d → ∀ p : ℝ, 1/8 ≤ p → p ≤ 3/4 →
      ∃ c : ℝ, unitWeight (Shift.whiteKernel.{v} sol.admissible) (scaling 2 γ) ρ d p c)
    (eigen : ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ ν,
      unitQ (Shift.whiteKernel.{v} sol.admissible) (scaling 2 γ) b Φ ν = b ^ ρ * Φ ν)
    (lim : ∀ᵐ w ∂P, IsLocallyFiniteMeasure (B w) ∧
      CriticalGeometry.realVague (fun n : ℕ => volume.withDensity
        (boundaryDensity Φ X (scaling 2 γ) ρ T (T * (1/2:ℝ)^n) w)) (B w)) :
    ∀ᵐ w ∂P, (B w).support = recoveredBoundary X T w ∧
      ∀ f : ℝ → ℝ≥0, Continuous f →
        (X T.toNNReal w : Measure ℝ) = Paths.densityMeasure f →
        (B w).support = frontier {x | f x = 0} := by
  have p : BoundaryPower P F μ X u (Shift.whiteKernel.{v} sol.admissible) 2 γ :=
    .inl ⟨W,sol,rfl,rfl⟩
  exact boundary_support_identification_actual p ht hp hr mf dom low hθ reg wider eigen lim

theorem boundary_support_stable {δ : Stable.Index} {N : Stable.MarkedPRM δ P F}
    (sol : Stable.LocalWeakSolution N γ μ X u)
    (ht : 0 < T) (hp : 0 < ρ) (hr : ρ < 1/2)
    (mf : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (low : positiveBoxes Φ) (hθ : 0 < θ) (reg : spectralHolder Φ D θ)
    (wider : ∀ d : ℝ, 128 ≤ d → ∀ p : ℝ, 1/8 ≤ p → p ≤ 3/4 →
      ∃ c : ℝ, unitWeight (Shift.jumpKernel.{v} (b := δ) sol.admissible) (scaling δ.val γ) ρ d p c)
    (eigen : ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ ν,
      unitQ (Shift.jumpKernel.{v} (b := δ) sol.admissible) (scaling δ.val γ) b Φ ν = b ^ ρ * Φ ν)
    (lim : ∀ᵐ w ∂P, IsLocallyFiniteMeasure (B w) ∧
      CriticalGeometry.realVague (fun n : ℕ => volume.withDensity
        (boundaryDensity Φ X (scaling δ.val γ) ρ T (T * (1/2:ℝ)^n) w)) (B w)) :
    ∀ᵐ w ∂P, (B w).support = recoveredBoundary X T w ∧
      ∀ f : ℝ → ℝ≥0, Continuous f →
        (X T.toNNReal w : Measure ℝ) = Paths.densityMeasure f →
        (B w).support = frontier {x | f x = 0} := by
  have p : BoundaryPower P F μ X u (Shift.jumpKernel.{v} (b := δ) sol.admissible) δ.val γ :=
    .inr ⟨δ,N,sol,rfl,rfl⟩
  exact boundary_support_identification_actual p ht hp hr mf dom low hθ reg wider eigen lim

end Unified.Theory15
end

#check @Unified.Theory15.support_of_power_solution
#print axioms Unified.Theory15.support_of_power_solution
#check @Unified.Theory15.boundary_support_gaussian
#print axioms Unified.Theory15.boundary_support_gaussian
#check @Unified.Theory15.boundary_support_stable
#print axioms Unified.Theory15.boundary_support_stable
