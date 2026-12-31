import Unified.DotTakeover.OrdinaryWindowPowerRestartActual
import Unified.DotTakeover.OrdinaryWindowBridgeActual
import Unified.DotTakeover.ClosedWindowTerminalLimitActual
import Unified.DotTakeover.OrdinaryWindowRealFinal
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Local16 CriticalGeometry
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.OrdinaryWindowActual
open Strong (Fixed)
open ClosedWindow (terminal white_terminal_limit_original marked_terminal_limit_original)
open G23.JointLaw (Joint WhiteData MarkedData WhiteLaw MarkedLaw IsKernel)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable Strong.cad_standard
/-- Exact original ordinary-window component on the ordinary strong
regularized solution law. The only unresolved original dependency is
the canonical power spectral weight bound. -/
theorem white_ordinary_window_original {γ ρ σ A c C : ℝ} (ha : RootAux.Admissible 2 γ)
    (hσ : 0<σ) (hσρ : σ<ρ) (hβ : 2*σ+SHEClosed.Joint.scaling 2 γ/2<1)
    (hA : 0≤A) (hc : 0<c) (hC : c<C)
    (spectral : SpectralBound (canonicalPowerKernel ha) (SHEClosed.Joint.scaling 2 γ) ρ A) :
    let k := SHEClosed.Joint.scaling 2 γ
    ∃ M : ℝ, 0≤M ∧ ∀ bseq : ℕ→Fixed 2,
      Tendsto (fun n => (bseq n).ξ) atTop (𝓝 0) →
      ∃ Q : ℕ→FM→ProbabilityMeasure (Joint WhiteData),
      (∀ n, IsKernel (Q n)) ∧ (∀ n μ, WhiteLaw.{0} (bseq n).regular γ μ (Q n μ)) ∧
      (∀ n μ R, WhiteLaw.{0} (bseq n).regular γ μ R → R=Q n μ) ∧
      ∀ (s : ℝ) (v : ℝ≥0), 0<s → s≤(v:ℝ) → (v:ℝ)≤1/2 →
        limsup (fun n => ⨆ μ : FM, ordinaryRealAverage s k c C (terminal v (Q n μ))) atTop ≤
          M*(s/((v:ℝ)+s))^σ := by
  intro k
  obtain ⟨D,d,hD,hd,hbridge⟩ := uniform_bridge_original ha
  obtain ⟨M,hM,h⟩ := white_ordinary_window_real ha hσ hσρ hβ hD hd hA hc hC
    (canonicalPowerKernel ha) hbridge (canonical_power_restart ha) spectral
  refine ⟨M,hM,?_⟩
  intro bseq hξ 
  exact h bseq hξ (fun v hv => white_terminal_limit_original ha hv)

/-- Exact original ordinary-window component on the ordinary strong
regularized solution law. The only unresolved original dependency is
the canonical power spectral weight bound. -/
theorem marked_ordinary_window_original (δ : Stable.Index) {γ ρ σ A c C : ℝ} (ha : RootAux.Admissible δ.val γ)
    (hσ : 0<σ) (hσρ : σ<ρ) (hβ : 2*σ+SHEClosed.Joint.scaling δ.val γ/2<1)
    (hA : 0≤A) (hc : 0<c) (hC : c<C)
    (spectral : SpectralBound (canonicalPowerKernel ha) (SHEClosed.Joint.scaling δ.val γ) ρ A) :
    let k := SHEClosed.Joint.scaling δ.val γ
    ∃ M : ℝ, 0≤M ∧ ∀ bseq : ℕ→Fixed δ.val,
      Tendsto (fun n => (bseq n).ξ) atTop (𝓝 0) →
      (∀ l r : ℝ, ∀ᶠ n in atTop, Icc l r ⊆ (bseq n).A) →
      ∃ Q : ℕ→FM→ProbabilityMeasure (Joint MarkedData),
      (∀ n, IsKernel (Q n)) ∧ (∀ n μ, MarkedLaw.{0} (α:=δ) (bseq n).regular γ μ (Q n μ)) ∧
      (∀ n μ R, MarkedLaw.{0} (α:=δ) (bseq n).regular γ μ R → R=Q n μ) ∧
      ∀ (s : ℝ) (v : ℝ≥0), 0<s → s≤(v:ℝ) → (v:ℝ)≤1/2 →
        limsup (fun n => ⨆ μ : FM, ordinaryRealAverage s k c C (terminal v (Q n μ))) atTop ≤
          M*(s/((v:ℝ)+s))^σ := by
  intro k
  obtain ⟨D,d,hD,hd,hbridge⟩ := uniform_bridge_original ha
  obtain ⟨M,hM,h⟩ := marked_ordinary_window_real δ ha hσ hσρ hβ hD hd hA hc hC
    (canonicalPowerKernel ha) hbridge (canonical_power_restart ha) spectral
  refine ⟨M,hM,?_⟩
  intro bseq hξ hInt
  exact h bseq hξ hInt (fun v hv => marked_terminal_limit_original δ ha hv)

end Unified.DotTakeover.OrdinaryWindowActual
#print axioms Unified.DotTakeover.OrdinaryWindowActual.white_ordinary_window_original
#print axioms Unified.DotTakeover.OrdinaryWindowActual.marked_ordinary_window_original

