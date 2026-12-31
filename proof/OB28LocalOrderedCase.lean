import OB28LocalScheme

noncomputable section
open MeasureTheory Filter Topology ProbabilityTheory SheTheorem Unified
open Unified.Couple Local16 Stable
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open SHEClosed.Actual (amplitude amplitude_pred)
open scoped NNReal ENNReal
namespace SHEUnified.DC30
universe v
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {α γ k c C : ℝ} {J : ℕ}

theorem OrderedCase.same_driver (z : OrderedCase P F α γ k c C J)
    (hg : 1/α ≤ γ) (hu : γ < 1) :
    ∃ (Z : ClockRoot.Driver P F α) (hB : α < 2 → Bornology.IsBounded z.A)
        (hf : α = 2 → z.A = Set.univ),
      let b : SHEClosed.Conditional.Scheme α := .regularized z.ξ z.hξ z.A z.interval hB hf
      SchemePath Z b γ z.μ z.X z.u ∧ SchemePath Z b γ z.ν z.Y z.v := by
  rcases z.driven with ⟨ha,hA,W,hx,hy⟩ | ⟨hA,a,N,ha,hx,hy⟩
  · subst α
    rw [← hA] at hx hy
    let hB : (2:ℝ) < 2 → Bornology.IsBounded z.A := fun h => (lt_irrefl _ h).elim
    exact ⟨.white W,hB,fun _ => hA,white_to_scheme z.hξ z.interval hB _ hg hu hx,
      white_to_scheme z.hξ z.interval hB _ hg hu hy⟩
  · subst α
    let hf : a.val = 2 → z.A = Set.univ := fun h => (a.property.2.ne h).elim
    exact ⟨.marked N,fun _ => hA,hf,marked_to_scheme z.hξ z.interval _ hf hg hu hx,
      marked_to_scheme z.hξ z.interval _ hf hg hu hy⟩

end SHEUnified.DC30
end
#check SHEUnified.DC30.OrderedCase.same_driver
#print axioms SHEUnified.DC30.OrderedCase.same_driver
