import Unified.DotTakeover.OrdinaryWindowSubcriticalV
import Unified.DotTakeover.OrdinaryWindowPowerRestartActual
import Unified.Local17.Drop32
import Unified.Local17.FixedTailWindow
import Unified.Local17.KernelScale
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Local17
open scoped NNReal ENNReal Topology
namespace Unified.DotTakeover.OrdinaryWindowSpectral
open Unified.Local17.Physical
open Unified.DotTakeover.OrdinaryWindowActual (canonicalPowerKernel)
set_option maxHeartbeats 1600000

theorem canonical_actual_law {α γ : ℝ} (ha : Unified.Local16.RootAux.Admissible α γ) :
    actualLaw.{0} (canonicalPowerKernel ha) α γ := by
  by_cases h : α=2
  · subst α
    rw [canonicalPowerKernel,dif_pos rfl]
    exact white_actual_law.{0} ⟨ha.power,ha.sub⟩
  · rw [canonicalPowerKernel,dif_neg h]
    exact jump_actual_law.{0} (a:=⟨α,⟨ha.lower,lt_of_le_of_ne ha.upper h⟩⟩) ⟨ha.power,ha.sub⟩

/-- From true actual state-only law, original compact-time window control and
subcritical radius decay. No exact-radius prefactor is assumed. -/
theorem actual_subcritical_V {K : Law} {α γ b ρ η : ℝ}
    (actual : actualLaw.{0} K α γ) (hb : b∈Ioo (0:ℝ) 1)
    (hη : 0<η) (hηρ : η<ρ)
    (rad : radiusLimit (transition K (powerIndex α γ) b) (b^ρ)) :
    ∃ A : ℝ, 0≤A ∧ ∀ q∈Ioc (0:ℝ) 1, ∀ μ,
      readQ K focus (powerIndex α γ) q wide μ≤A*q^η*wide μ := by
  obtain ⟨starts,unit,_⟩ := actual_states actual
  have sc := actual_scaling actual
  obtain ⟨_,ini,sem,_,law⟩ := state_interface starts (fun μ => (unit μ).2.1) sc
  obtain ⟨C,hC,hTail⟩ := actual_tail26 actual
  have tail : fixedTail K b C := fun μ => tail26_short (hTail b hb) μ
  obtain ⟨L,hL,win⟩ := window_of_fixed_tail starts (scale_law sc sem) hb
    (le_trans (by norm_num : (0:ℝ)≤1/2) (power_half actual)) hC tail
  exact subcritical_V_bound hb hL hη hηρ ini law (scale_law sc sem) win rad

theorem canonical_subcritical_V {α γ b ρ η : ℝ} (ha : Unified.Local16.RootAux.Admissible α γ)
    (hb : b∈Ioo (0:ℝ) 1) (hη : 0<η) (hηρ : η<ρ)
    (rad : radiusLimit (transition (canonicalPowerKernel ha)
      (SHEClosed.Joint.scaling α γ) b) (b^ρ)) :
    ∃ A : ℝ, 0≤A ∧ ∀ q∈Ioc (0:ℝ) 1, ∀ μ,
      readQ (canonicalPowerKernel ha) focus (SHEClosed.Joint.scaling α γ) q wide μ
        ≤A*q^η*wide μ := by
  exact actual_subcritical_V (canonical_actual_law ha) hb hη hηρ rad

end Unified.DotTakeover.OrdinaryWindowSpectral
#print axioms Unified.DotTakeover.OrdinaryWindowSpectral.canonical_actual_law
#print axioms Unified.DotTakeover.OrdinaryWindowSpectral.actual_subcritical_V
#print axioms Unified.DotTakeover.OrdinaryWindowSpectral.canonical_subcritical_V

