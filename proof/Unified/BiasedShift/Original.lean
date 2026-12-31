import Unified.BiasedShift.ActualTail

noncomputable section
open MeasureTheory Set Filter Topology SheTheorem ProbabilityTheory
open scoped NNReal ENNReal Topology RealInnerProductSpace
open SHEClosed.Conditional (Scheme)
namespace Unified.BiasedShift
open Unified.Local16 ClockRoot Window05

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {F : Filtration ℝ≥0 mΩ}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
  {α γ ξ D : ℝ} {d : Driver P F α} {hξ : 0 < ξ} {U : Set ℝ}
  {hord : OrdConnected U} {hBd : α < 2 → Bornology.IsBounded U} {hFull : α = 2 → U = univ}
  {μ : FiniteMeasure ℝ} {X Y : Paths.Process Ω} {u v : Paths.Field Ω} {r s δ : ℝ≥0}

/-- The whole original biased shift bound, for the literal probability
increment and the actual regularized same-driver ordered pair.
The sole former compensated-tail interface is discharged by L28. -/
theorem biased_shift_regularized_probability_actual (h : Range α γ) (π : ProbabilityMeasure ℝ)
    {m : ℝ} (hm : 0 < m)
    (hx : SchemePath d (.regularized ξ hξ U hord hBd hFull) γ (μ+m.toNNReal • π.toFiniteMeasure) Y v)
    (hy : SchemePath d (.regularized ξ hξ U hord hBd hFull) γ μ X u)
    (ho : ∀ᵐ ω ∂P, ∀ t, (X t ω : Measure ℝ) ≤ (Y t ω : Measure ℝ))
    (hs : 0 < s) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hT : time r s δ ≤ 2)
    (hD : 31+(δ:ℝ) ≤ D) (hD' : D ≤ 34) {F₀ : ℝ} (hF : 1 ≤ F₀) :
    let Q := Bias.law P (ratio Y X m) 2
    let R := relativeScheme (.regularized ξ hξ U hord hBd hFull) γ Y X v u
    Q[(failure X r s δ α γ D F₀ R).indicator (1:Ω → ℝ) | F r] ≤ᵐ[Q]
      (fun _ => resultC α γ (DotBias6.tailFactor α)*(δ:ℝ)^(cPrime α γ)*F₀^(-cPrime α γ)) := by
  have hTail := regularized_compensatedTail_actual h hx hy ho hm (start_mass_difference μ π hm.le)
  exact biased_shift_probability_increment h π hm hx hy ho (DotBias6.tailFactor_nonneg α)
    hTail hs hδ hδ' hT hD hD' hF

/-- Literal supremum normalization and original relative clock; the
segment clock is the difference of the cumulative original clocks by
relative_clock_diff_real and the proved almost-sure finiteness. -/
theorem biased_shift_regularized_raw_sup_actual (h : Range α γ) (π : ProbabilityMeasure ℝ)
    {m : ℝ} (hm : 0 < m)
    (hx : SchemePath d (.regularized ξ hξ U hord hBd hFull) γ (μ+m.toNNReal • π.toFiniteMeasure) Y v)
    (hy : SchemePath d (.regularized ξ hξ U hord hBd hFull) γ μ X u)
    (ho : ∀ᵐ ω ∂P, ∀ t, (X t ω : Measure ℝ) ≤ (Y t ω : Measure ℝ))
    (hs : 0 < s) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hT : time r s δ ≤ 2)
    (hD : 31+(δ:ℝ) ≤ D) (hD' : D ≤ 34) {F₀ : ℝ} (hF : 1 ≤ F₀) :
    let Q := Bias.law P (ratio Y X m) 2
    let R : ℝ≥0 → Ω → ℝ → ℝ := fun t ω y => Unified.Local16.relative U ξ γ Y X v u ω t y
    Q[({ω | ENNReal.ofReal (F₀ * (δ:ℝ)^(c α γ) *
      (1+(Unified.Tail.clock α r (time r s δ) R ω).toReal)^(K α γ)) <
      rawMax X r s δ α γ D ω / ENNReal.ofReal (initial X r s α γ D ω)}).indicator (1:Ω → ℝ) | F r] ≤ᵐ[Q]
        (fun _ => resultC α γ (DotBias6.tailFactor α)*(δ:ℝ)^(cPrime α γ)*F₀^(-cPrime α γ)) := by
  intro Q R
  have hR : relativeScheme (.regularized ξ hξ U hord hBd hFull) γ Y X v u = R := by
    funext t ω y
    exact relativeScheme_regularized h hξ hord hBd hFull
  have hh := biased_shift_regularized_probability_actual h π hm hx hy ho hs hδ hδ' hT hD hD' hF
  dsimp only at hh
  rw [hR, failure_eq_sup hF hδ R] at hh
  simpa only [level,normalizedMax_eq] using hh

theorem biased_shift_constants_positive (h : Range α γ) :
    0 < c α γ ∧ 0 < cPrime α γ ∧ 0 < K α γ ∧
      0 < 1+resultC α γ (DotBias6.tailFactor α) :=
  ⟨c_pos h,cPrime_pos h,K_pos h,zero_lt_one.trans_le
    (le_add_of_nonneg_right (resultC_nonneg (DotBias6.tailFactor_nonneg α)))⟩

end Unified.BiasedShift
#print axioms Unified.BiasedShift.biased_shift_regularized_probability_actual
#print axioms Unified.BiasedShift.biased_shift_regularized_raw_sup_actual
#print axioms Unified.BiasedShift.biased_shift_constants_positive
