import Unified.DotTakeover.TerminalInterval.Original
import Unified.DotTakeover.TerminalInterval.L35Correlation

/-! Apply the actual continuum-to-Borel proof from L34.  No lattice
duality, convexity or truncation hypothesis is required in this route. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open Unified.Local16
open Unified.Local17.Physical (powerIndex)
open Unified.Laplace30.DualOrder (ContinuousPairs)
open scoped NNReal ENNReal
namespace Unified.TerminalInterval
universe v

theorem order_one_via_L34 {α γ : ℝ} (a : RootAux.Admissible α γ)
    (h : ContinuousPairs.{v} α γ) : OrderOne.{v} α γ :=
  orderOne_of_corr (corr_from_continuous a h)

theorem biased_via_L34 {α γ : ℝ} (ha : 1 < α) (ha' : α ≤ 2)
    (hg : 1/α ≤ γ) (hg' : γ < 1) (hcont : ContinuousPairs.{v} α γ)
    (p : ℝ) (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ Biased.{v} α γ p C :=
  biased_terminal_interval_laplace ha ha' hg hg'
    (order_one_via_L34 ⟨ha,ha',hg,hg'⟩ hcont) p hp

theorem uniform_via_L34 {α γ : ℝ} (ha : 1 < α) (ha' : α ≤ 2)
    (hg : 1/α ≤ γ) (hg' : γ < 1) (hcont : ContinuousPairs.{v} α γ) :
    ∃ R : ℝ → ℝ, ∀ p : ℝ, 0 < p → 0 < R p ∧ Biased.{v} α γ p (R p) :=
  uniform_p ha ha' hg hg' (order_one_via_L34 ⟨ha,ha',hg,hg'⟩ hcont)

theorem biased_literal_via_L34 {α γ : ℝ} (ha : 1 < α) (ha' : α ≤ 2)
    (hg : 1/α ≤ γ) (hg' : γ < 1) (hcont : ContinuousPairs.{v} α γ)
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
  biased_literal ha ha' hg hg' (corr_from_continuous ⟨ha,ha',hg,hg'⟩ hcont) p hp

end Unified.TerminalInterval
