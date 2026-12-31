import Unified.Local20.CompactWitness
import Unified.Local20.Jordan

/-! Signed initial datum and total-variation heat field, with the
conditional inequalities ordered exactly as in linearWitness. -/
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local20
open scoped Unified.Conv

variable {Ω : Type*} {G : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    [F.IsComplete P] [F.IsRightContinuous]
    {a : Stable.Index} {ι κ : Type*} [Countable ι] [Countable κ]
    {σ : Ω → SignedMeasure ℝ} {b U R : Ω → Field}
    {M : ℝ≥0 → Ω → Hilbert}

def variationHeat (σ : Ω → SignedMeasure ℝ) (ω : Ω) (p : ℝ × ℝ) :=
  ∫ y, heatKernel p.1 (p.2-y) ∂(σ ω).totalVariation

theorem jump_signed_witness {e : HilbertBasis ι ℝ Hilbert}
    {D : Stable.MarkedPRM a P F} {d : HilbertBasis κ ℝ Conv.Space}
    (hG : G ≤ F 0) (ht : Measurable[F 0] (fun ω => (σ ω).totalVariation))
    (he : ∀ A : Set ℝ, MeasurableSet A → Measurable[F 0] (fun ω => σ ω A))
    (hi : Integrable (fun ω => (σ ω).totalVariation.real univ) P)
    (hb : Coefficient P (threshold a.val (stableCost a)) b) (pb : Tail.Pred F (readField b))
    (pu : Tail.Pred F (readField U)) (iu : FiniteWeighted P 2 U)
    (ir : FiniteWeighted P a.val R) (pr : Tail.Pred F (readField (forcing b U R)))
    (hu : Mild P (start (posStart ∘ σ) - start (negStart ∘ σ)) M U)
    (j : Tail.Jump e D (driver (forcing b U R)) 0 1 univ M)
    (posξ : CompactPositive D d b (posStart ∘ σ)) (posη : CompactPositive D d b (negStart ∘ σ)) :
    witness G (F 0) P U (variationHeat σ)
      (residualClock a.val R) a.val (errorCost (stableCost a)) := by
  obtain ⟨hξ,hη⟩ := jordan_meas ht he
  obtain ⟨iξ,iη⟩ := jordan_mass hi (fun A hA => (he A hA).mono (F.le 0) le_rfl)
  have h : variationHeat σ = initialField (posStart ∘ σ) + initialField (negStart ∘ σ) := by
    funext ω p
    exact (jordan_heat (σ ω) p.1 p.2).symm
  rw [h]
  exact jump_witness_of_compact hG hξ iξ hη iη hb pb pu iu ir pr hu j posξ posη

end Unified.Local20

#check Unified.Local20.jump_signed_witness
#print axioms Unified.Local20.jump_signed_witness
