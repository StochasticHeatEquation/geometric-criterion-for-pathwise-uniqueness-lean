import Unified.DotTakeover.TerminalInterval.StableEntry
import Unified.DotTakeover.TerminalInterval.WhiteEntry

/-! The only pending analytic input in the unified route is the
one-start, fixed-time convergence of the actual marked mesh. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open Unified.Local16
open Unified.Local17.Physical (powerIndex)
open scoped NNReal ENNReal
namespace Unified.TerminalInterval
universe v

def MarkedReads (α γ : ℝ) : Prop :=
  ∀ δ : Stable.Index, δ.val = α → StableMass.OneGrid.{v} δ γ

theorem reads_at_two (γ : ℝ) : MarkedReads.{v} 2 γ :=
  fun δ e => False.elim (δ.property.2.ne e)

theorem reads_of_stable {δ : Stable.Index} {γ : ℝ}
    (h : StableMass.OneGrid.{v} δ γ) : MarkedReads.{v} δ.val γ := by
  intro η e
  have eq : η = δ := Subtype.ext e
  subst η
  exact @h

theorem realized_via_reads {α γ : ℝ} (a : RootAux.Admissible α γ)
    (h : MarkedReads.{v} α γ) : RealizedMass.{v} α γ := by
  intro Ω m P p F c r d
  cases d with
  | white W =>
    exact mass_of_pairs a (WhiteTrace.white_pairs a.power a.sub) (.white W)
  | @marked δ N =>
    intro b μ ν t ht
    exact StableMass.realized_marked (h δ rfl) N b a μ ν t ht

theorem order_one_via_reads {α γ : ℝ} (a : RootAux.Admissible α γ)
    (h : MarkedReads.{v} α γ) : OrderOne.{v} α γ :=
  (mass_iff_order_one a).1 (realized_via_reads a h)

theorem uniform_via_reads {α γ : ℝ} (ha : 1 < α) (ha' : α ≤ 2)
    (hg : 1/α ≤ γ) (hg' : γ < 1) (h : MarkedReads.{v} α γ) :
    ∃ R : ℝ → ℝ, ∀ p : ℝ, 0 < p → 0 < R p ∧ Biased.{v} α γ p (R p) :=
  uniform_p ha ha' hg hg' (order_one_via_reads ⟨ha,ha',hg,hg'⟩ h)

theorem biased_literal_via_reads {α γ : ℝ} (ha : 1 < α) (ha' : α ≤ 2)
    (hg : 1/α ≤ γ) (hg' : γ < 1) (reads : MarkedReads.{v} α γ)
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
          fun w => C * (1+(h:ℝ)^(-k)*HeatStart.evolve (Y s w) h y)^(-p) := by
  obtain ⟨C,hC,H⟩ := biased_terminal_interval_laplace ha ha' hg hg'
    (order_one_via_reads ⟨ha,ha',hg,hg'⟩ reads) p hp
  refine ⟨C,hC,?_⟩
  intro Ω m P hP F hF hR d b l hl π₀ hπ lo hi init X Y u v x z s h hh ht y
  have e := physical_biased (d:=d) (b:=b) H hl π₀ init x z s h hh ht y
  simpa only [pay, obs_integral, test_div, level] using e

end Unified.TerminalInterval
