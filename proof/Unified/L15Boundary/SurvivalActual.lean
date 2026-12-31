import Unified.L15Boundary.CriticalActual
import Unified.L15Boundary.PhysicalLayers

/-! A second construction of physical survival, using scalar convolution
at αγ=1 and the nonzero increment with a test-driver substitution otherwise.
The ordered construction gives an independent route in every universe. -/
open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified
open Unified.Local17.Physical
open SHEUnified.Group19.Triangle
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEUnified.BoundaryFive
universe v
variable {α γ b : ℝ} {K : Law}

theorem survival_from_ordered (law : actualLaw.{v} K α γ)
    (hb : b ∈ Ioo (0:ℝ) 1) : localSurvival K (powerIndex α γ) b := by
  rcases law with ⟨hg,rfl,rfl,_⟩ | ⟨a,hg,rfl,rfl,_⟩
  · exact ordered_kernel_survival.{v} none hg hb
  · exact ordered_kernel_survival.{v} (some a) hg hb

theorem survival_from_layers (ha : 1 < α ∧ α ≤ 2)
    (strict : 1 < α*γ) (law : actualLaw.{v} K α γ)
    (hb : b ∈ Ioo (0:ℝ) 1) : localSurvival K (powerIndex α γ) b := by
  rcases law with ⟨hg,rfl,rfl,_⟩ | ⟨a,hg,rfl,rfl,_⟩
  · exact strict_layer_survival.{v} none ha hg strict hb
  · exact strict_layer_survival.{v} (some a) ha hg strict hb

theorem survival_by_parameter (ha : 1 < α ∧ α ≤ 2)
    (hg : 1/α ≤ γ ∧ γ < 1) (law : actualLaw.{0} K α γ)
    (hb : b ∈ Ioo (0:ℝ) 1) : localSurvival K (powerIndex α γ) b := by
  have ge : 1 ≤ α * γ := (div_le_iff₀' (zero_lt_one.trans ha.1)).mp hg.1
  rcases ge.eq_or_lt with h | h
  · exact CriticalRange.critical_survival ha h.symm law hb
  · exact survival_from_layers ha h law hb

theorem survival_one_step (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) :
    ∀ K, actualLaw.{0} K α γ → localSurvival K (powerIndex α γ) (1/1024) := by
  have ge : 1 ≤ α * γ := (div_le_iff₀' (zero_lt_one.trans ha.1)).mp hg.1
  rcases ge.eq_or_lt with h | h
  · exact CriticalRange.critical_one_step ha h.symm
  · exact fun _ law => survival_from_layers ha h law (by constructor <;> norm_num)

end SHEUnified.BoundaryFive
