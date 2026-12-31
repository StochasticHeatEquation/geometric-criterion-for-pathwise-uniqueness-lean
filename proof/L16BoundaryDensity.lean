import L16BoundaryOriginal

/-! Independent reading of the original dyadic parameter and compact tests.
Unroll the assumptions on the spectral witness, including positivity only
on nonempty boxes. The wider weight estimate is used just at exponent 8. -/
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

open scoped CompactlySupported

theorem boundary_support_from_original_density
    (sol : BoundaryPower P F μ X u K α γ)
    (ht : 0 < T) (hp : 0 < ρ) (hr : ρ < 1/2)
    (mf : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (low : ∀ A : ℝ, 0 < A → (∃ ν, A⁻¹ ≤ heatMoment ν 1 ∧ heatMoment ν 128 ≤ A) →
      ∃ δ : ℝ, 0 < δ ∧ ∀ ν, A⁻¹ ≤ heatMoment ν 1 ∧ heatMoment ν 128 ≤ A → δ ≤ Φ ν)
    (hθ : 0 < θ)
    (reg : ∀ ν ξ, |Φ ν - Φ ξ| ≤ D * (1+heatMoment ν 128+heatMoment ξ 128)^(1/2:ℝ) *
      (heatMoment (variationState ν ξ) 128) ^ θ)
    (wider : ∀ d : ℝ, 128 ≤ d → ∀ p : ℝ, 1/8 ≤ p → p ≤ 3/4 →
      ∃ c : ℝ, ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ ν,
        unitQ K (scaling α γ) b (fun ξ => heatMoment ξ d ^ p * (1+heatMoment ξ 1)^(-8:ℝ)) ν ≤
          c * b^ρ * (wide 128 ν + heatMoment ν d ^ p * (1+heatMoment ν 1)^(-8:ℝ)))
    (eigen : ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ ν,
      unitQ K (scaling α γ) b Φ ν = b ^ ρ * Φ ν)
    (lim : ∀ᵐ w ∂P, IsLocallyFiniteMeasure (B w) ∧
      ∀ g : C_c(ℝ, ℝ), Tendsto (fun n : ℕ =>
        let h := T / 2^n
        ∫ y, g y ∂(volume.withDensity (fun x =>
          ENNReal.ofReal (h ^ (-ρ) * Φ (zoomState (X (T-h).toNNReal w) h (scaling α γ) x)))))
        atTop (𝓝 (∫ y, g y ∂B w)))
    (pre : ∀ a b : ℝ, a < b →
      @NullMeasurableSet Ω (⨆ t : ℝ≥0, ⨆ _ : t < T.toNNReal, F t)
        {w | (recoveredBoundary X T w ∩ Ioo a b).Nonempty}
        (P.trim (beforeTerminal_le F T))) :
    ∀ᵐ w ∂P, (B w).support = recoveredBoundary X T w ∧
      ∀ f : ℝ → ℝ≥0, Continuous f →
        (X T.toNNReal w : Measure ℝ) = Paths.densityMeasure f →
        (B w).support = frontier {x | f x = 0} := by
  have pos : positiveBoxes Φ := by
    intro A ha
    by_cases h : ∃ ν, A⁻¹ ≤ heatMoment ν 1 ∧ heatMoment ν 128 ≤ A
    · exact low A ha h
    exact ⟨1, one_pos, fun ν hv => (h ⟨ν,hv⟩).elim⟩
  refine boundary_support_identification_original sol ht hp hr mf dom pos hθ reg wider eigen ?_ pre
  filter_upwards [lim] with w hw
  refine ⟨hw.1,?_⟩
  have time (n : ℕ) : T * (1 / 2 : ℝ) ^ n = T / 2^n := by
    rw [div_pow,one_pow,← mul_div_assoc,mul_one]
  unfold CriticalGeometry.realVague
  simp only [time]
  exact hw.2

end Unified.Theory15
end

#check @Unified.Theory15.boundary_support_from_original_density
#print axioms Unified.Theory15.boundary_support_from_original_density
