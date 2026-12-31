import Unified.DotTakeover.OrdinaryWindowSubcriticalActual
import Unified.Local17.PhysicalRadius
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Local17
open scoped NNReal ENNReal Topology
namespace Unified.DotTakeover.OrdinaryWindowSpectral
open Unified.Local17.Physical
open Unified.DotTakeover.OrdinaryWindowActual (canonicalPowerKernel)
set_option maxHeartbeats 600000

/-- Root limit exists at the actual radius at every fixed b∈(0,1).
This does not assert the original strict spectral radius range. -/
theorem actual_radius_limit {K : Law} {α γ b : ℝ}
    (actual : actualLaw.{0} K α γ) (hb : b∈Ioo (0:ℝ) 1) :
    radiusLimit (transition K (powerIndex α γ) b) (radius (transition K (powerIndex α γ) b)) := by
  obtain ⟨starts,unit,_⟩ := actual_states actual
  have sc := actual_scaling actual
  obtain ⟨_,_,sem,_,law⟩ := state_interface starts (fun μ => (unit μ).2.1) sc
  obtain ⟨C,hC,hTail⟩ := actual_tail26 actual
  have tail : fixedTail K b C := fun μ => tail26_short (hTail b hb) μ
  obtain ⟨L,hL,win⟩ := window_of_fixed_tail starts (scale_law sc sem) hb
    (le_trans (by norm_num : (0:ℝ)≤1/2) (power_half actual)) hC tail
  have mV : Measurable V := measurable_weight my mz (1/4) 8
  have hbound (μ : State) : act (transition K (powerIndex α γ) b) V μ≤L*V μ := by
    have h := win b ⟨le_rfl,hb.2.le⟩ μ.val
    rw [← restore_V,read_act mV,restoreZero_val] at h
    exact h
  exact radius_limit hb (law b ⟨hb.1,hb.2.le⟩) (M:=1) (by norm_num) hL (fun μ _ => hbound μ)

theorem canonical_radius_limit {α γ b : ℝ} (ha : Unified.Local16.RootAux.Admissible α γ)
    (hb : b∈Ioo (0:ℝ) 1) :
    radiusLimit (transition (canonicalPowerKernel ha) (SHEClosed.Joint.scaling α γ) b)
      (radius (transition (canonicalPowerKernel ha) (SHEClosed.Joint.scaling α γ) b)) :=
  actual_radius_limit (canonical_actual_law ha) hb

/-- Only the original spectral exponent/radius identity is left by the
unconditional existence of the root limit at the canonical radius. -/
theorem canonical_subcritical_radius_identity {α γ b ρ η : ℝ} (ha : Unified.Local16.RootAux.Admissible α γ)
    (hb : b∈Ioo (0:ℝ) 1) (hη : 0<η) (hηρ : η<ρ)
    (hrad : radius (transition (canonicalPowerKernel ha) (SHEClosed.Joint.scaling α γ) b)=b^ρ) :
    ∃ A : ℝ, 0≤A ∧ ∀ q∈Ioc (0:ℝ) 1, ∀ μ,
      readQ (canonicalPowerKernel ha) focus (SHEClosed.Joint.scaling α γ) q wide μ ≤ A*q^η*wide μ := by
  have h := canonical_radius_limit ha hb
  rw [hrad] at h
  exact canonical_subcritical_V ha hb hη hηρ h

end Unified.DotTakeover.OrdinaryWindowSpectral
#print axioms Unified.DotTakeover.OrdinaryWindowSpectral.actual_radius_limit
#print axioms Unified.DotTakeover.OrdinaryWindowSpectral.canonical_radius_limit
#print axioms Unified.DotTakeover.OrdinaryWindowSpectral.canonical_subcritical_radius_identity

