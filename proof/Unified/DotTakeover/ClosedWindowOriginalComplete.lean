import Unified.DotTakeover.ClosedWindowTerminalLimitActual
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Local16
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.ClosedWindow
open Strong (Fixed)
open G23.JointLaw (Joint WhiteData MarkedData WhiteLaw MarkedLaw IsKernel)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable Strong.cad_standard

theorem white_closed_window_original {u k γ : ℝ} (hu : 0<u) {v : ℝ≥0} (hv : 0<v)
    (K : Set (ℝ×State)) (hK : IsCompact K) (J : Set ℝ) (hJ : IsClosed J)
    (C : ℝ≥0∞) (b : ℕ→Fixed 2) (hγ : RootAux.Admissible 2 γ)
    (hξ : Tendsto (fun n => (b n).ξ) atTop (𝓝 0))
    (bound : ∀ p∈K, ∀ L : ProbabilityMeasure State, WhitePowerTerminal γ v p.2 L → chance u k p.1 J L≤C) :
    ∃ Q : ℕ→State→ProbabilityMeasure (Joint WhiteData),
      (∀ n, IsKernel (Q n)) ∧ (∀ n μ, WhiteLaw.{0} (b n).regular γ μ (Q n μ)) ∧
      (∀ n μ R, WhiteLaw.{0} (b n).regular γ μ R → R=Q n μ) ∧
      limsup (fun n => ⨆ p∈K, chance u k p.1 J (terminal v (Q n p.2))) atTop≤C :=
    white_closed_window_actual hu hv K hK J hJ C b hγ hξ (white_terminal_limit_original hγ hv) bound

theorem marked_closed_window_original (δ : Stable.Index) {u k γ : ℝ} (hu : 0<u) {v : ℝ≥0} (hv : 0<v)
    (K : Set (ℝ×State)) (hK : IsCompact K) (J : Set ℝ) (hJ : IsClosed J)
    (C : ℝ≥0∞) (b : ℕ→Fixed δ.val) (hγ : RootAux.Admissible δ.val γ)
    (hξ : Tendsto (fun n => (b n).ξ) atTop (𝓝 0))
    (hA : ∀ l r : ℝ, ∀ᶠ n in atTop, Icc l r ⊆ (b n).A)
    (bound : ∀ p∈K, ∀ L : ProbabilityMeasure State, MarkedPowerTerminal δ γ v p.2 L → chance u k p.1 J L≤C) :
    ∃ Q : ℕ→State→ProbabilityMeasure (Joint MarkedData),
      (∀ n, IsKernel (Q n)) ∧ (∀ n μ, MarkedLaw.{0} (α:=δ) (b n).regular γ μ (Q n μ)) ∧
      (∀ n μ R, MarkedLaw.{0} (α:=δ) (b n).regular γ μ R → R=Q n μ) ∧
      limsup (fun n => ⨆ p∈K, chance u k p.1 J (terminal v (Q n p.2))) atTop≤C :=
    marked_closed_window_actual δ hu hv K hK J hJ C b hγ hξ hA (marked_terminal_limit_original δ hγ hv) bound
end Unified.DotTakeover.ClosedWindow

#print axioms Unified.DotTakeover.ClosedWindow.white_closed_window_original
#print axioms Unified.DotTakeover.ClosedWindow.marked_closed_window_original

