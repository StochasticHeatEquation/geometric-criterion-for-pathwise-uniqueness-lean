import OB28LocalOrderedCase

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

/-- If events with arbitrarily small failure probability carry the same
domain condition, that domain condition holds almost everywhere. -/
theorem guard_of_every_cost {Q : Measure Ω} [IsFiniteMeasure Q] {A : Ω → Prop}
    (h : ∀ e : ℝ, 0 < e → ∃ B : Set Ω, Q.real Bᶜ ≤ e ∧ ∀ w ∈ B, A w) :
    ∀ᵐ w ∂Q, A w := by
  let E := {w | ¬ A w}
  have h0 : Q.real E ≤ 0 := by
    by_contra! hpos
    obtain ⟨B,hB,hA⟩ := h (Q.real E / 2) (half_pos hpos)
    have hs : E ⊆ Bᶜ := by
      intro w hw hw'
      exact hw (hA w hw')
    exact (not_lt_of_ge ((ENNReal.toReal_mono (measure_ne_top Q Bᶜ)
      (measure_mono hs)).trans hB)) (half_lt_self hpos)
  have hz : (Q E).toReal = 0 := le_antisymm h0 ENNReal.toReal_nonneg
  exact ae_iff.mpr ((ENNReal.toReal_eq_zero_iff _).mp hz |>.resolve_right (measure_ne_top Q E))

theorem no_regularity_threshold
    (T : ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
      {J : ℕ}, OrderedCase P F α γ k c C J → Prop)
    (J₀ : ℕ) (h : ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
      {J : ℕ}, J₀ ≤ J → ∀ z : OrderedCase P F α γ k c C J, T z) :
    atSmall.{v} α γ k c C T := by
  filter_upwards [eventually_ge_atTop J₀] with J hj
  exact ⟨1,0,one_pos,le_rfl,fun z _ _ => h hj z⟩

end SHEUnified.DC30
end
#check SHEUnified.DC30.guard_of_every_cost
#print axioms SHEUnified.DC30.guard_of_every_cost
#check SHEUnified.DC30.no_regularity_threshold
#print axioms SHEUnified.DC30.no_regularity_threshold
