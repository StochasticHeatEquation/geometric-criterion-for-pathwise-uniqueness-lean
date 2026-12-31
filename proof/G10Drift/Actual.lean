import G10Drift.Unit
import Unified.Local18.ActualPositiveBands
import Unified.Theory03.PowerShortIntervalUnit

/-! Applications to both power kernels on the fixed ordinary project.
All imported mathematical inputs are already named in the baseline. -/
noncomputable section
open MeasureTheory Filter Set SheTheorem Unified
open ProbabilityTheory hiding moment moment_zero
open scoped Topology ENNReal NNReal
open Unified.Local17 Unified.Local17.Physical
open SHEUnified.Group12.Drift
namespace SHEUnified.Group10Drift
variable {K : Law} {k b s D l m C : ℝ}

universe v
variable {α γ : ℝ}

theorem actual_data (h : actualLaw.{v} K α γ) : KernelData K (powerIndex α γ) := by
  obtain ⟨start,unit,zero⟩ := actual_states h
  exact data_of_states start zero (actual_scaling h) (fun μ => (unit μ).2.2) (power_half h)

theorem actual_bands (h : actualLaw.{v} K α γ) :
    ∃ B : ℝ, 0 ≤ B ∧ CenteredBands K (powerIndex α γ) γ B := by
  obtain ⟨B,p,w⟩ := Local18.actual_pointwise_bands h
  exact ⟨B,p,fun μ ne => (w μ ne 0).1⟩

theorem actual_exponential_down (h : actualLaw.{v} K α γ) :
    ∃ a : ℝ, 0 < a ∧ ∀ b ∈ Ioo (0:ℝ) 1, ∀ μ : FM,
      Physical.down K b μ ≤ 2 * Real.exp (-a * moment μ 1 ^ (1-γ)) := by
  obtain ⟨B,p,w⟩ := actual_bands h
  exact exponential_down (actual_data h) (Local18.actual_band_exponents h) p w

theorem actual_zoom_weight_drift (hd : 128 ≤ D) :
    ∃ b₀ ∈ Ioo (0:ℝ) 1, ∀ (K : Law) (α γ : ℝ), actualLaw.{v} K α γ →
      (∀ b ∈ Ioc (0:ℝ) b₀, Step K (powerIndex α γ) D b) ∧
      Outside K (powerIndex α γ) D := by
  obtain ⟨b₀,h₀,assemble⟩ := from_unit hd
  refine ⟨b₀,h₀,?_⟩
  intro K α γ h
  obtain ⟨B,p,w⟩ := actual_bands h
  obtain ⟨H,R,ph,pr,s⟩ := Theory03.power_unit_survival h
  exact assemble K (powerIndex α γ) γ B H R (actual_data h)
    (Local18.actual_band_exponents h) p w ph pr s

theorem actual_for_width (h : actualLaw.{v} K α γ) (hd : 128 ≤ D) :
    let k := powerIndex α γ
    (∃ b₀ ∈ Ioo (0:ℝ) 1, ∀ b ∈ Ioc (0:ℝ) b₀, ∃ M C : ℝ, 0 < M ∧ 0 ≤ C ∧
      ∀ l ∈ Icc (1/8:ℝ) (3/4), ∀ m ∈ Icc (6:ℝ) 12,
        (∀ s ∈ Ioc (0:ℝ) 1, ∀ μ, Integrable (W D l m) (full K k s μ)) ∧
        (∀ s ∈ Icc b 1, ∀ μ, act (full K k s) (W D l m) μ ≤ C * W D l m μ) ∧
        ∀ μ, act (full K k b) (W D l m) μ ≤
          b^(3/2:ℝ) * W D l m μ + (region M).indicator (fun _ => C) μ) ∧
    (∀ b ∈ Ioo (0:ℝ) 1, ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ μ : FM,
      Integrable (tailTest D R) (full K k b μ) ∧
      0 ≤ act (full K k b) (tailTest D R) μ ∧
      act (full K k b) (tailTest D R) μ ≤ ε * moment μ D) := by
  obtain ⟨b₀,h₀,w⟩ := actual_zoom_weight_drift.{v} hd
  exact ⟨⟨b₀,h₀,(w K α γ h).1⟩,(w K α γ h).2⟩

end SHEUnified.Group10Drift
end

#check SHEUnified.Group10Drift.actual_data
#print axioms SHEUnified.Group10Drift.actual_data
#check SHEUnified.Group10Drift.actual_bands
#print axioms SHEUnified.Group10Drift.actual_bands
#check SHEUnified.Group10Drift.actual_exponential_down
#print axioms SHEUnified.Group10Drift.actual_exponential_down
#check SHEUnified.Group10Drift.actual_zoom_weight_drift
#print axioms SHEUnified.Group10Drift.actual_zoom_weight_drift
#check SHEUnified.Group10Drift.actual_for_width
#print axioms SHEUnified.Group10Drift.actual_for_width
