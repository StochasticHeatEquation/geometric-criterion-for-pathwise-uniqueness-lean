import Unified.CoupleProjection

/-! Joining possibly different sample spaces over the same observed input. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Couple
universe u v w
variable {Ω : Type u} {Δ : Type v} {Γ : Type w} {E : Type*}
    [m : MeasurableSpace Ω] [d : MeasurableSpace Δ] [c : MeasurableSpace Γ]
    [n : MeasurableSpace E] {P : Measure Ω} {Q : Measure Δ} {R : Measure Γ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    {X : Γ → Ω} {Y : Γ → Δ} {L : Ω → E} {K : Δ → E}


structure Fiber (P : Measure Ω) (Q : Measure Δ) (R : Measure Γ)
    (L : Ω → E) (K : Δ → E) (X : Γ → Ω) (Y : Γ → Δ) : Prop where
  left : MeasurePreserving X R P
  right : MeasurePreserving Y R Q
  agree : L ∘ X =ᵐ[R] K ∘ Y
  project : ∀ B, MeasurableSet B →
    R[oneOn (Y ⁻¹' B) | m.comap X] =ᵐ[R] Q[oneOn B | n.comap K] ∘ Y

end Unified.Couple
