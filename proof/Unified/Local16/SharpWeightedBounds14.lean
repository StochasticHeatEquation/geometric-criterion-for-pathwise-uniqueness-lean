import Unified.Local16.SharpWeightedInitial14
import Unified.Theory15.MildAfterCutKernel
noncomputable section
open MeasureTheory Set Filter SheTheorem Unified
open scoped NNReal ENNReal Topology RealInnerProductSpace Unified.Theory15.AfterCut
namespace SHEG14.SharpWeighted
open Unified.Local16.Weighted Unified.Theory15.AfterCut

theorem strip_slab (δ : ℝ≥0) : strip 0 (δ:ℝ) = slab 0 δ := by
  rw [slab_eq,strip,Measure.restrict_congr_set Ioo_ae_eq_Ioc,NNReal.coe_zero]

theorem kernel_meas (D r z : ℝ) : Measurable (exactKernel D r z) := by
  rw [← kernel_eq]
  exact measurable_quotient _ _ _

theorem exact_kernel_H {D : ℝ} {δ r : ℝ≥0} (hD : 31+(δ:ℝ) ≤ D) (hD' : D ≤ 34)
    (hr : r ≤ δ) (hd : δ ≤ 1) (z : ℝ) :
    ∃ g : E 0 δ, (⇑g =ᵐ[slab 0 δ] exactKernel D r z) ∧ ‖g‖^2 ≤ sharpC := by
  have h := sharp_toLp (kernel_meas D r z) (kernel_nonneg D r z)
    (sharp_kernel_full hD hD' r.coe_nonneg (NNReal.coe_le_coe.mpr hr)
      (by exact_mod_cast hd) z)
  exact Eq.rec (motive := fun ν _ => ∃ g : Lp ℝ 2 ν,
    (⇑g =ᵐ[ν] exactKernel D r z) ∧ ‖g‖^2 ≤ sharpC) h (strip_slab δ)

theorem exact_initial_H (μ : FiniteMeasure ℝ) {D : ℝ} {δ : ℝ≥0}
    (hD : 31+(δ:ℝ) ≤ D) (hD' : D ≤ 34) (hd : δ ≤ 1) :
    ∃ g : E 0 δ, (⇑g =ᵐ[slab 0 δ] initialN μ D) ∧ ‖g‖^2 ≤ sharpC := by
  have h := sharp_toLp (initialN_meas μ D) (initialN_nonneg μ D)
    (sharp_initial_bound μ hD hD' δ.coe_nonneg (by exact_mod_cast hd))
  exact Eq.rec (motive := fun ν _ => ∃ g : Lp ℝ 2 ν,
    (⇑g =ᵐ[ν] initialN μ D) ∧ ‖g‖^2 ≤ sharpC) h (strip_slab δ)

/-- The norm bounds hold for the literal original weighted kernel and initial
density on the physical open slab, not merely an operator norm bound. -/
theorem exact_bounds (μ : FiniteMeasure ℝ) {D : ℝ} {δ : ℝ≥0}
    (hD : 31+(δ:ℝ) ≤ D) (hD' : D ≤ 34) (hd : δ ≤ 1) :
    (∃ g : E 0 δ, (⇑g =ᵐ[slab 0 δ] initialN μ D) ∧ ‖g‖^2 ≤ sharpC) ∧
    ∀ r : ℝ≥0, r ≤ δ → ∀ z : ℝ,
      ∃ g : E 0 δ, (⇑g =ᵐ[slab 0 δ] exactKernel D r z) ∧ ‖g‖^2 ≤ sharpC :=
  ⟨exact_initial_H μ hD hD' hd,fun _ hr z => exact_kernel_H hD hD' hr hd z⟩

end SHEG14.SharpWeighted
#print axioms SHEG14.SharpWeighted.exact_bounds
