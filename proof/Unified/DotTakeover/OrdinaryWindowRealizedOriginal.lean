import Unified.DotTakeover.OrdinaryWindowPowerRestartActual
import Unified.DotTakeover.OrdinaryWindowBridgeActual
import Unified.DotTakeover.ClosedWindowTerminalLimitActual
import Unified.DotTakeover.OrdinaryWindowRealFinal
import Unified.DotTakeover.EarlyWindowStopGlue
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Local16 CriticalGeometry
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.OrdinaryWindowActual
open Strong (Fixed)
open ClosedWindow (terminal white_terminal_limit_original marked_terminal_limit_original)
open Unified.DotTakeover.EarlyWindow (actualTerminalProb)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable Strong.cad_standard
set_option maxHeartbeats 1000000

theorem exhausts_intervals {α : ℝ} {Bn : ℕ→Fixed α} (h : HitLimit27.Exhausts Bn) :
    ∀ l r : ℝ, ∀ᶠ n in atTop, Icc l r ⊆ (Bn n).A := by
  intro l r
  let R := max |l| |r|+1
  have hR : 0<R := by dsimp [R]; linarith [le_max_left |l| |r|,abs_nonneg l]
  filter_upwards [h.2 R hR] with n hn
  apply subset_trans ?_ hn
  intro y hy
  exact ⟨by dsimp [R]; linarith [neg_abs_le l,le_max_left |l| |r|,hy.1],
    by dsimp [R]; linarith [le_abs_self r,le_max_right |l| |r|,hy.2]⟩

/-- Complete original ordinary-window estimate on the actual ordinary
regularized terminal kernels, with only the original spectral V bound
remaining. Bridge, compact terminal transfer and power restart are proved. -/
theorem white_ordinary_realized_original {γ ρ σ A c C : ℝ} (ha : RootAux.Admissible 2 γ)
    (hσ : 0<σ) (hσρ : σ<ρ) (hβ : 2*σ+SHEClosed.Joint.scaling 2 γ/2<1)
    (hA : 0≤A) (hc : 0<c) (hC : c<C)
    (spectral : SpectralBound (canonicalPowerKernel ha) (SHEClosed.Joint.scaling 2 γ) ρ A)
    {Ωn : ℕ→Type*} [mn : ∀ n, MeasurableSpace (Ωn n)]
    {Pn : ∀ n, Measure (Ωn n)} {Fn : ∀ n, Filtration ℝ≥0 (mn n)}
    [∀ n, IsProbabilityMeasure (Pn n)] [∀ n, (Fn n).IsComplete (Pn n)] [∀ n, (Fn n).IsRightContinuous]
    {Bn : ℕ→Fixed 2} {Wn : ∀ n, WhiteNoise (Pn n) (Fn n)}
    (hex : HitLimit27.Exhausts Bn)
    (K : ℕ→ℝ≥0→Unified.Laplace30.Terminal)
    (hK : ∀ n, Unified.Hit27.Realized (ClockRoot.Driver.white (Wn n)) (Bn n) γ (K n)) :
    ∃ M : ℝ, 0≤M ∧ ∀ (s : ℝ) (v : ℝ≥0), 0<s → s≤(v:ℝ) → (v:ℝ)≤1/2 →
      limsup (fun n => ⨆ μ : FM, ordinaryRealAverage s (SHEClosed.Joint.scaling 2 γ) c C
        (actualTerminalProb (K n) (hK n) v μ)) atTop ≤ M*(s/(s+(v:ℝ)))^σ := by
  obtain ⟨D,d,hD,hd,hbridge⟩ := uniform_bridge_original ha
  obtain ⟨M,hM,h⟩ := white_ordinary_window_real ha hσ hσρ hβ hD hd hA hc hC
    (canonicalPowerKernel ha) hbridge (canonical_power_restart ha) spectral
  obtain ⟨Q,hkQ,hQ,huQ,hwin⟩ := h Bn hex.1 
    (fun v hv => white_terminal_limit_original ha hv)
  have hMap (n : ℕ) (v : ℝ≥0) (μ : FM) :
      terminal v (Q n μ)=actualTerminalProb (K n) (hK n) v μ := by
    apply ProbabilityMeasure.toMeasure_injective
    obtain ⟨X,z,hsol,hm⟩ := hK n μ
    rw [ClosedWindow.white_any_ambient ha (huQ n) hsol v,ProbabilityMeasure.toMeasure_map]
    exact hm v
  refine ⟨M,hM,?_⟩
  intro s v hs hsv hv
  simpa only [hMap,add_comm (v:ℝ) s] using hwin s v hs hsv hv

/-- Complete original ordinary-window estimate on the actual ordinary
regularized terminal kernels, with only the original spectral V bound
remaining. Bridge, compact terminal transfer and power restart are proved. -/
theorem marked_ordinary_realized_original (δ : Stable.Index) {γ ρ σ A c C : ℝ} (ha : RootAux.Admissible δ.val γ)
    (hσ : 0<σ) (hσρ : σ<ρ) (hβ : 2*σ+SHEClosed.Joint.scaling δ.val γ/2<1)
    (hA : 0≤A) (hc : 0<c) (hC : c<C)
    (spectral : SpectralBound (canonicalPowerKernel ha) (SHEClosed.Joint.scaling δ.val γ) ρ A)
    {Ωn : ℕ→Type*} [mn : ∀ n, MeasurableSpace (Ωn n)]
    {Pn : ∀ n, Measure (Ωn n)} {Fn : ∀ n, Filtration ℝ≥0 (mn n)}
    [∀ n, IsProbabilityMeasure (Pn n)] [∀ n, (Fn n).IsComplete (Pn n)] [∀ n, (Fn n).IsRightContinuous]
    {Bn : ℕ→Fixed δ.val} {Dn : ∀ n, Stable.MarkedPRM δ (Pn n) (Fn n)}
    (hex : HitLimit27.Exhausts Bn)
    (K : ℕ→ℝ≥0→Unified.Laplace30.Terminal)
    (hK : ∀ n, Unified.Hit27.Realized (ClockRoot.Driver.marked (Dn n)) (Bn n) γ (K n)) :
    ∃ M : ℝ, 0≤M ∧ ∀ (s : ℝ) (v : ℝ≥0), 0<s → s≤(v:ℝ) → (v:ℝ)≤1/2 →
      limsup (fun n => ⨆ μ : FM, ordinaryRealAverage s (SHEClosed.Joint.scaling δ.val γ) c C
        (actualTerminalProb (K n) (hK n) v μ)) atTop ≤ M*(s/(s+(v:ℝ)))^σ := by
  obtain ⟨D,d,hD,hd,hbridge⟩ := uniform_bridge_original ha
  obtain ⟨M,hM,h⟩ := marked_ordinary_window_real δ ha hσ hσρ hβ hD hd hA hc hC
    (canonicalPowerKernel ha) hbridge (canonical_power_restart ha) spectral
  obtain ⟨Q,hkQ,hQ,huQ,hwin⟩ := h Bn hex.1 (exhausts_intervals hex) 
    (fun v hv => marked_terminal_limit_original δ ha hv)
  have hMap (n : ℕ) (v : ℝ≥0) (μ : FM) :
      terminal v (Q n μ)=actualTerminalProb (K n) (hK n) v μ := by
    apply ProbabilityMeasure.toMeasure_injective
    obtain ⟨X,z,hsol,hm⟩ := hK n μ
    rw [ClosedWindow.marked_any_ambient ha (huQ n) hsol v,ProbabilityMeasure.toMeasure_map]
    exact hm v
  refine ⟨M,hM,?_⟩
  intro s v hs hsv hv
  simpa only [hMap,add_comm (v:ℝ) s] using hwin s v hs hsv hv

end Unified.DotTakeover.OrdinaryWindowActual
#print axioms Unified.DotTakeover.OrdinaryWindowActual.white_ordinary_realized_original
#print axioms Unified.DotTakeover.OrdinaryWindowActual.marked_ordinary_realized_original

