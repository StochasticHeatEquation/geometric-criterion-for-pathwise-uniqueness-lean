import Unified.DotTakeover.TerminalInterval.WhitePair

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open Unified.Local16
open Unified.Local17.Physical (powerIndex)
open scoped NNReal ENNReal
namespace Unified.TerminalInterval
universe v

theorem white_uniform {γ : ℝ} (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1) :
    ∃ R : ℝ → ℝ, ∀ p : ℝ, 0 < p → 0 < R p ∧ Biased.{v} 2 γ p (R p) :=
  uniform_via_L34 (by norm_num) le_rfl hg hg' (WhiteTrace.white_pairs hg hg')

theorem white_biased_literal {γ : ℝ} (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1)
    (p : ℝ) (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
      {d : ClockRoot.Driver P F 2} {b : Strong.Fixed 2}
      {l : ℝ}, 0 < l → ∀ (π₀ : Measure ℝ) [IsProbabilityMeasure π₀]
      {lo hi : State}, hi.toMeasure = ENNReal.ofReal l • π₀ + lo.toMeasure →
      ∀ {X Y : Paths.Process Ω} {u v : Paths.Field Ω},
      SchemePath d b.scheme γ hi X u → SchemePath d b.scheme γ lo Y v →
      ∀ s h : ℝ≥0, 0 < h → s+h ≤ 2 → ∀ y : ℝ,
        let k := powerIndex 2 γ
        let Q := Bias.law P (ratio X Y l) 2
        IsProbabilityMeasure Q ∧
        Q[fun w => Real.exp (-(∫ x, (Metric.ball y (Real.sqrt h)).indicator
          (fun _ => (1:ℝ)) x / (h:ℝ)^(k+1/2) ∂(Y (s+h) w).toMeasure)) | F s] ≤ᵐ[Q]
          fun w => C * (1+(h:ℝ)^(-k)*HeatStart.evolve (Y s w) h y)^(-p) :=
  biased_literal_via_L34 (by norm_num) le_rfl hg hg' (WhiteTrace.white_pairs hg hg') p hp

end Unified.TerminalInterval
