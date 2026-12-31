import Unified.Laplace30.DriftSlice
import Unified.Laplace30.OrdinaryStops

/-! Entry point from just the ordinary stopped exponential identities.
Spatial integrability and the integrating factor are both derived. -/
open MeasureTheory ProbabilityTheory Filter Set Real SheTheorem
open Unified.Local16 Unified.Local17.Physical
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Laplace30.Coarse

universe u
set_option maxHeartbeats 900000
local instance : BorelSpace State := Theory15.stateBorel

variable {α γ e K R η δ : ℝ} {T : ℝ≥0} {r : Regularization α}
    {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {D : ClockRoot.Driver P F α} {X : Paths.Process Ω} {a : Paths.Field Ω} {μ : State}

def RawStops (r : Regularization α) (γ K e R δ : ℝ) (T : ℝ≥0)
    (P : Measure Ω) (μ : State) (X : Paths.Process Ω) (a : Paths.Field Ω) : Prop :=
  ∃ τ : ℕ → Ω → ℝ≥0, (∀ᵐ ω ∂P, ∀ᶠ n in atTop, τ n ω = T) ∧
    ∀ n, OrdinaryDecomposition P δ ((T:ℝ)+δ) (payoff (V K e R ((T:ℝ)+δ)) μ)
      (stoppedValue K e R δ T X (τ n)) (stoppedRate r γ K e R δ T X a (τ n))

def RawIto (r : Regularization α) (γ : ℝ) (T : ℝ≥0) : Prop :=
  ∀ (Ω : Type u) [m : MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (F : Filtration ℝ≥0 m) [F.IsComplete Q] [F.IsRightContinuous]
    (D : ClockRoot.Driver Q F α) (μ : State) (X : Paths.Process Ω) (a : Paths.Field Ω),
    SchemePath D r.scheme γ μ X a → ∀ K e R δ : ℝ,
    0 < K → 0 < e → 0 < R → 0 < δ → δ ≤ 1 → RawStops r γ K e R δ T Q μ X a

theorem raw_to_terminal (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (sol : SchemePath D r.scheme γ μ X a)
    (hK : 0 < K) (he : 0 < e) (hed : e*(α-α*γ) = 2)
    (hKe : 3*2^α*e ≤ (K * exp (-2*e))^(α-α*γ))
    (hR : 0 < R) (hD : Icc (-(R+Real.sqrt (24*e))) (R+Real.sqrt (24*e)) ⊆ r.D)
    (hξη : r.ξ ≤ η) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hη : δ^e = η) (ht : (T:ℝ) ≤ 2)
    (hl : RawStops r γ K e R δ T P μ X a) :
    exp (-(obs (V K e R ((T:ℝ)+δ)) μ + charge K e R r.ξ γ δ T T)) ≤
      ∫ ω, payoff (V K e R δ) (X T ω) ∂P := by
  obtain ⟨τ,htau,hdec⟩ := hl
  exact ordinary_to_terminal ha hg hK he hed hKe hR hD hξη hδ hδ' hη ht
    (a := a) ⟨τ,htau,scheme_drift_integrable ha hg sol hK he hδ T R,hdec⟩

end Unified.Laplace30.Coarse
