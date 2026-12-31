import Unified.L15Boundary.Mass
import Unified.Theory15.WeakPastDetectionSupport

/-! L10 supplies support identification for any given version. Here we
apply it to the precise limit used in the moment and energy estimates. -/

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter SheTheorem Unified
open CriticalGeometry SHEClosed.Joint SHEClosed.Actual
open scoped NNReal ENNReal Topology
noncomputable section

namespace SHEUnified.BoundaryFive
universe v
local notation "FM" => FiniteMeasure ℝ
local notation "Law" => Unified.Local17.Physical.Law

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FM}
    {K : Law} {Φ : FM → ℝ} {α γ k T ρ A D θ M b : ℝ}

open Unified.Theory14

set_option maxHeartbeats 2200000 in
theorem mass_from_spectrum (sol : BoundarySolution P F K α γ μ X u)
    (hm : μ ≠ 0) (ht : 0 < T) (sp : Spectrum K (scaling α γ) ρ Φ) :
    ∃ B : Ω → Measure ℝ, BoundaryMass P Φ X (scaling α γ) ρ T B := by
  obtain ⟨D,θ,hθ,reg⟩ := sp.holder
  obtain ⟨b,M,hb,sb,⟨n,dy⟩,hm',dr⟩ := sp.drift
  have nd : 1 ≤ n := by
    by_contra hn
    have hz : n = 0 := by omega
    rw [dy,hz,pow_zero] at sb
    exact lt_irrefl _ sb
  have rate : b^(3/2:ℝ) = b * Real.sqrt b := by
    rw [show (3/2:ℝ) = 1 + 1/2 by norm_num, Real.rpow_add hb,
      Real.rpow_one, Real.sqrt_eq_rpow]
  simp only [rate] at dr
  refine boundary_mass sol hm ht sp ?_
  intro B _ lim
  have base : Theory15.BoundaryPower P F μ X u K α γ := sol
  have hit := Theory15.boundary_support_identification (B := B) base ht
    sp.exponent.1 sp.exponent.2 sp.meas sp.dom sp.boxes hθ reg sp.wider sp.eigen
    hm' hb sb ⟨n,nd,dy⟩ dr lim
  exact hit.mono (fun _ h => h.1)

end SHEUnified.BoundaryFive
