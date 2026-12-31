import Unified.DotTakeover.TerminalInterval.ActualTerminal35

/- Independent review witness. No assumption on any grid, restart, or bias law. -/
open MeasureTheory Set Filter ProbabilityTheory SheTheorem
open Unified.Local16 Unified.Local17.Physical
open scoped NNReal ENNReal
noncomputable section
namespace Unified.TerminalInterval.IndependentL33
universe w

theorem interval_amount (η : FiniteMeasure ℝ) (h : ℝ≥0) (y a : ℝ) :
    (∫ x, (Metric.ball y (Real.sqrt h)).indicator (fun _ => (1:ℝ)) x / (h:ℝ)^a
      ∂η.toMeasure) =
    η.toMeasure.real (Ioo (y - Real.sqrt h) (y + Real.sqrt h)) / (h:ℝ)^a := by
  have hball : Metric.ball y (Real.sqrt h) =
      Ioo (y - Real.sqrt h) (y + Real.sqrt h) := by
    ext z
    rw [Metric.mem_ball, Real.dist_eq, abs_lt, Set.mem_Ioo]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  rw [integral_div, integral_indicator_const _ measurableSet_ball, smul_eq_mul, mul_one,
    hball]

theorem paper {α γ : ℝ} (ha : 1 < α) (ha' : α ≤ 2)
    (hg : 1/α ≤ γ) (hg' : γ < 1) (p : ℝ) (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
      (d : ClockRoot.Driver P F α)
      (ξ : ℝ) (hξ : 0 < ξ) (A : Set ℝ) (iA : OrdConnected A)
      (bA : α < 2 → Bornology.IsBounded A) (fA : α = 2 → A = univ)
      (l : ℝ), 0 < l → ∀ (π₀ : Measure ℝ) [IsProbabilityMeasure π₀]
      (lo hi : FiniteMeasure ℝ), hi.toMeasure = lo.toMeasure + ENNReal.ofReal l • π₀ →
      ∀ (X Y : Paths.Process Ω) (u v : Paths.Field Ω),
      SchemePath d (.regularized ξ hξ A iA bA fA) γ hi X u →
      SchemePath d (.regularized ξ hξ A iA bA fA) γ lo Y v →
      ∀ s h : ℝ≥0, 0 < h → s+h ≤ 2 → ∀ y : ℝ,
        let k := (3 - α) / (2 * (α - α * γ))
        let Q := P.withDensity (fun ω => ENNReal.ofReal
          ((((X 2 ω).mass : ℝ) - ((Y 2 ω).mass : ℝ)) / l))
        IsProbabilityMeasure Q ∧
        Q[fun ω => Real.exp (-((Y (s+h) ω).toMeasure.real
          (Ioo (y - Real.sqrt h) (y + Real.sqrt h)) / (h:ℝ)^(k+1/2))) | F s] ≤ᵐ[Q]
          fun ω => C * (1+(h:ℝ)^(-k)*
            (∫ z, heatKernel h (y-z) ∂(Y s ω).toMeasure))^(-p) := by
  obtain ⟨C,hC,H⟩ := Actual35.literal.{w} ha ha' hg hg' p hp
  refine ⟨C,hC,?_⟩
  intro Ω m P ip F c r d ξ hξ A iA bA fA l hl π₀ hπ lo hi init X Y u v x z s h hh ht y
  let b : Strong.Fixed α := ⟨ξ,hξ,A,iA,bA,fA⟩
  have e := H (d:=d) (b:=b) (lo:=lo) (hi:=hi) hl π₀
    (init.trans (add_comm _ _)) x z s h hh ht y
  simpa only [interval_amount, powerIndex, Bias.law, ratio, massDifference,
    HeatStart.evolve] using e

set_option pp.universes true
#check @paper
#print axioms paper
#print axioms interval_amount
#print ClockRoot.Driver
#print SchemePath
#print Strong.Fixed
#print SHEClosed.Actual.amplitude
#print SHEClosed.Actual.Tight.Series.WhitePath
#print SHEClosed.Actual.Tight.Series.MarkedPath
#print Paths.WeakData
#print Gaussian.WeakIdentity
#print Stable.LocalIdentity
#print Stable.MarkedPRM
#print SheTheorem.WhiteNoise
#print SheTheorem.heatKernel
#check @ordinary_terminal_interval_mass
#print axioms ordinary_terminal_interval_mass
#check @half_interval
#print axioms half_interval
#check @ordinary_laplace
#print axioms ordinary_laplace
#print Actual35.literal
end Unified.TerminalInterval.IndependentL33
end
