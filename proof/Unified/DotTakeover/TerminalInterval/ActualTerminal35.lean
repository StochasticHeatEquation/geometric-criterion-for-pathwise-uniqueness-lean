import Unified.DotTakeover.TerminalInterval.ActualGrid35
import Unified.DotTakeover.TerminalInterval.ReadBranches

/- Use the R5 bias and Gaussian proofs unchanged. The parameter conditions
   on the regularization are already quantified inside OneGrid. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open Unified.Local16
open Unified.Local17.Physical (powerIndex)
open scoped NNReal ENNReal
namespace Unified.TerminalInterval.Actual35
universe v

theorem reads (α γ : ℝ) : MarkedReads.{v} α γ :=
  fun δ _ => oneGrid.{v} δ γ

theorem orderOne {α γ : ℝ} (a : RootAux.Admissible α γ) : OrderOne.{v} α γ :=
  order_one_via_reads a (reads.{v} α γ)

theorem uniform {α γ : ℝ} (ha : 1 < α) (ha' : α ≤ 2) (hg : 1/α ≤ γ) (hg' : γ < 1) :
    ∃ R : ℝ → ℝ, ∀ p : ℝ, 0 < p → 0 < R p ∧ Biased.{v} α γ p (R p) :=
  uniform_via_reads ha ha' hg hg' (reads.{v} α γ)

/-- The constant precedes the sample space, the input, both solutions and the cut. -/
theorem literal {α γ : ℝ} (ha : 1 < α) (ha' : α ≤ 2)
    (hg : 1/α ≤ γ) (hg' : γ < 1)
    (p : ℝ) (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
      {d : ClockRoot.Driver P F α} {b : Strong.Fixed α}
      {l : ℝ}, 0 < l → ∀ (π₀ : Measure ℝ) [IsProbabilityMeasure π₀]
      {lo hi : State}, hi.toMeasure = ENNReal.ofReal l • π₀ + lo.toMeasure →
      ∀ {X Y : Paths.Process Ω} {u v : Paths.Field Ω},
      SchemePath d b.scheme γ hi X u → SchemePath d b.scheme γ lo Y v →
      ∀ s h : ℝ≥0, 0 < h → s+h ≤ 2 → ∀ y : ℝ,
        let k := powerIndex α γ
        let Q := Bias.law P (ratio X Y l) 2
        IsProbabilityMeasure Q ∧
        Q[fun w => Real.exp (-(∫ x, (Metric.ball y (Real.sqrt h)).indicator
          (fun _ => (1:ℝ)) x / (h:ℝ)^(k+1/2) ∂(Y (s+h) w).toMeasure)) | F s] ≤ᵐ[Q]
          fun w => C * (1+(h:ℝ)^(-k)*HeatStart.evolve (Y s w) h y)^(-p) :=
  biased_literal_via_reads ha ha' hg hg' (reads.{v} α γ) p hp

end Unified.TerminalInterval.Actual35
end
