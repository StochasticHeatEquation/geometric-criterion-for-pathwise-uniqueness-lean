import Unified.DotTakeover.EarlyWindowFromOrdinary
import Unified.DotTakeover.OrdinaryWindowOriginalComplete

noncomputable section
universe uΩ
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace SheTheorem Unified Unified.Local16
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.EarlyWindow.ActualPair
open SHEUnified.G20Exact.Entropy (Time H terminal)
open G23.JointLaw (path path_meas path_agrees Joint WhiteData MarkedData WhiteLaw MarkedLaw IsKernel)
open Unified.DotTakeover.OrdinaryWindowActual (ordinaryRealAverage canonicalPowerKernel)
open Unified.Local16.Bias
attribute [local instance] EarlyWindowPoly.SampleLaw.m EarlyWindowPoly.SampleLaw.pProb EarlyWindowPoly.SampleLaw.qProb SHEUnified.R2B.weak_borel
  SHEUnified.R2B.weak_countable Strong.cad_standard
set_option maxHeartbeats 1400000

/-- Gaussian case from the original Q_b V ≤ A b^ρ V clause
of the spectral proposition, with V read on the actual power kernel. -/
theorem white_early_window_spectral {γ σ ρ A H0 c0 C0 : ℝ}
    (ha : RootAux.Admissible 2 γ) (hσ : 0 < σ) (hσρ : σ < ρ) (hρ : ρ < 1/2)
    (hβ : 2*σ + SHEClosed.Joint.scaling 2 γ/2 < 1)
    (hH0 : 1 ≤ H0) (hc0 : 0 < c0) (hC0 : 0 < C0)
    (hA : 0 ≤ A)
    (spectral : ∀ q ∈ Ioc (0:ℝ) 1, ∀ ν : FM,
      Unified.Local17.readQ (canonicalPowerKernel ha) Unified.Local17.Physical.focus
        (SHEClosed.Joint.scaling 2 γ) q Unified.Local17.Physical.wide ν ≤
          A*q^ρ*Unified.Local17.Physical.wide ν) :
    let k := SHEClosed.Joint.scaling 2 γ
    ∃ M : ℝ, 0 ≤ M ∧
    ∀ {Ω : ℕ → Type uΩ} [m : ∀ n, MeasurableSpace (Ω n)]
      {P : ∀ n, Measure (Ω n)} {F : ∀ n, Filtration ℝ≥0 (m n)}
      [∀ n, IsProbabilityMeasure (P n)] [∀ n, (F n).IsComplete (P n)]
      [∀ n, (F n).IsRightContinuous]
      {X Y : ∀ n, Paths.Process (Ω n)} {v w : ∀ n, Paths.Field (Ω n)}
      {μ ν : ℕ → FM} {B : ℕ → Strong.Fixed 2} {d K : ℕ → ℝ}
      {W : ∀ n, WhiteNoise (P n) (F n)},
      Tendsto (fun n => (B n).ξ) atTop (𝓝 0) →
      (∀ n, SchemePath (ClockRoot.Driver.white (W n)) (B n).scheme γ (μ n) (X n) (v n)) →
      (∀ n, SchemePath (ClockRoot.Driver.white (W n)) (B n).scheme γ (ν n) (Y n) (w n)) →
      (∀ n, ∀ᵐ ω ∂P n, ∀ t, (Y n t ω : Measure ℝ) ≤ (X n t ω : Measure ℝ)) →
      (∀ n, 0 < d n) → (∀ n, ((μ n).mass : ℝ) - ((ν n).mass : ℝ) = d n) →
      Tendsto K atTop atTop →
      ∀ G : ℝ, 0 < G →
      (∀ n, (∫ ω, min (K n) (Real.log (ratio (X n) (Y n) (d n) 2 ω))
        ∂Bias.law (P n) (ratio (X n) (Y n) (d n)) 2) < G) →
      ∃ e : ℕ → ℝ, (∀ n, 0 ≤ e n) ∧ Tendsto e atTop (𝓝 0) ∧
      ∀ h u : ℝ, 0 < u → u ≤ h → h ≤ 1/4 →
      ∀ᶠ n in atTop, eventBracket (P n) (X n) (Y n) (d n) h u k H0 c0 C0 ≤
        M*(1+G)*u^σ + e n := by
  apply white_early_window_ordinary ha hσ (by linarith) hH0 hc0 hC0
  have hc := mul_pos hc0 (heatKernel_pos (by norm_num : (0:ℝ) < 1) 1)
  have hC : c0*heatKernel 1 1 < max (Real.sqrt H0*C0) (c0*heatKernel 1 1+1) :=
    (show c0*heatKernel 1 1 < c0*heatKernel 1 1+1 by linarith).trans_le (le_max_right _ _)
  exact OrdinaryWindowActual.white_ordinary_window_original ha hσ hσρ hβ hA hc hC spectral

/-- Marked stable case from the original Q_b V ≤ A b^ρ V clause
of the spectral proposition, with V read on the actual power kernel. -/
theorem marked_early_window_spectral (δ : Stable.Index) {γ σ ρ A H0 c0 C0 : ℝ}
    (ha : RootAux.Admissible δ.val γ) (hσ : 0 < σ) (hσρ : σ < ρ) (hρ : ρ < 1/2)
    (hβ : 2*σ + SHEClosed.Joint.scaling δ.val γ/2 < 1)
    (hH0 : 1 ≤ H0) (hc0 : 0 < c0) (hC0 : 0 < C0)
    (hA : 0 ≤ A)
    (spectral : ∀ q ∈ Ioc (0:ℝ) 1, ∀ ν : FM,
      Unified.Local17.readQ (canonicalPowerKernel ha) Unified.Local17.Physical.focus
        (SHEClosed.Joint.scaling δ.val γ) q Unified.Local17.Physical.wide ν ≤
          A*q^ρ*Unified.Local17.Physical.wide ν) :
    let k := SHEClosed.Joint.scaling δ.val γ
    ∃ M : ℝ, 0 ≤ M ∧
    ∀ {Ω : ℕ → Type uΩ} [m : ∀ n, MeasurableSpace (Ω n)]
      {P : ∀ n, Measure (Ω n)} {F : ∀ n, Filtration ℝ≥0 (m n)}
      [∀ n, IsProbabilityMeasure (P n)] [∀ n, (F n).IsComplete (P n)]
      [∀ n, (F n).IsRightContinuous]
      {X Y : ∀ n, Paths.Process (Ω n)} {v w : ∀ n, Paths.Field (Ω n)}
      {μ ν : ℕ → FM} {B : ℕ → Strong.Fixed δ.val} {d K : ℕ → ℝ}
      {D : ∀ n, Stable.MarkedPRM δ (P n) (F n)},
      Tendsto (fun n => (B n).ξ) atTop (𝓝 0) →
      (∀ l r : ℝ, ∀ᶠ n in atTop, Icc l r ⊆ (B n).A) →
      (∀ n, SchemePath (ClockRoot.Driver.marked (D n)) (B n).scheme γ (μ n) (X n) (v n)) →
      (∀ n, SchemePath (ClockRoot.Driver.marked (D n)) (B n).scheme γ (ν n) (Y n) (w n)) →
      (∀ n, ∀ᵐ ω ∂P n, ∀ t, (Y n t ω : Measure ℝ) ≤ (X n t ω : Measure ℝ)) →
      (∀ n, 0 < d n) → (∀ n, ((μ n).mass : ℝ) - ((ν n).mass : ℝ) = d n) →
      Tendsto K atTop atTop →
      ∀ G : ℝ, 0 < G →
      (∀ n, (∫ ω, min (K n) (Real.log (ratio (X n) (Y n) (d n) 2 ω))
        ∂Bias.law (P n) (ratio (X n) (Y n) (d n)) 2) < G) →
      ∃ e : ℕ → ℝ, (∀ n, 0 ≤ e n) ∧ Tendsto e atTop (𝓝 0) ∧
      ∀ h u : ℝ, 0 < u → u ≤ h → h ≤ 1/4 →
      ∀ᶠ n in atTop, eventBracket (P n) (X n) (Y n) (d n) h u k H0 c0 C0 ≤
        M*(1+G)*u^σ + e n := by
  apply marked_early_window_ordinary δ ha hσ (by linarith) hH0 hc0 hC0
  have hc := mul_pos hc0 (heatKernel_pos (by norm_num : (0:ℝ) < 1) 1)
  have hC : c0*heatKernel 1 1 < max (Real.sqrt H0*C0) (c0*heatKernel 1 1+1) :=
    (show c0*heatKernel 1 1 < c0*heatKernel 1 1+1 by linarith).trans_le (le_max_right _ _)
  exact OrdinaryWindowActual.marked_ordinary_window_original δ ha hσ hσρ hβ hA hc hC spectral

end Unified.DotTakeover.EarlyWindow.ActualPair
#print axioms Unified.DotTakeover.EarlyWindow.ActualPair.white_early_window_spectral
#print axioms Unified.DotTakeover.EarlyWindow.ActualPair.marked_early_window_spectral
