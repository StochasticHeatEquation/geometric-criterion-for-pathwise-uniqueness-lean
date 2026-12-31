import G19WhiteLimit
import G19MarkLimit
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild
open SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open SHEClosed.Actual.Tight SHEClosed.Actual.PathSpace SHEClosed.Actual.Inclusion
open SheTheorem Unified.Stable
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEUnified.Group19.Triangle

open SHEClosed.Actual.Limit Slab
open scoped CompactlySupported
attribute [local instance] batch_metric
universe w
variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {u : Paths.Field Ω} {v : ℕ → Paths.Field Ω} {U : Paths.Process Ω}
    {μ δ : FiniteMeasure ℝ} {a : Stable.Index} {γ : ℝ}

open RegularizedBounds

theorem lower_local {α : ℝ} {b : Paths.Field Ω} {M : ℝ≥0}
    (e : Energy P α γ u b M) : LocalField P u := by
  filter_upwards [e.paths] with w hw T
  obtain ⟨_,h₂,h₁⟩ := hw T
  unfold IntegrableOn at h₁
  rw [← RegularizedBounds.window] at h₂ h₁
  have eq (z : Plane) : (SHEClosed.Weighted.field u w z : ℝ≥0∞) =
      ‖Local16.ClockRoot.realField u w z‖ₑ := by
    simp [SHEClosed.Weighted.field,Local16.ClockRoot.realField,Real.eNorm_eq_ofReal_abs]
  simp_rw [eq]
  exact ⟨h₁.hasFiniteIntegral,by
    rw [norm_sq h₂.aestronglyMeasurable]
    exact ENNReal.pow_lt_top h₂.eLpNorm_lt_top⟩

theorem white_local_full {W : WhiteNoise P F} (h : Gaussian.WeakSolution W γ μ U u) :
    LocalField P u :=
  lower_local (Local16.white_regularized_bounds (white_as_power_path h) le_rfl).1.energy

theorem marked_local_full {D : MarkedPRM a P F} (h : LocalWeakSolution D γ μ U u) :
    LocalField P u :=
  lower_local (Local16.marked_regularized_bounds (marked_as_power_path h) le_rfl).1.energy

end SHEUnified.Group19.Triangle
end

#check @SHEUnified.Group19.Triangle.lower_local
#print axioms SHEUnified.Group19.Triangle.lower_local
#check @SHEUnified.Group19.Triangle.white_local_full
#print axioms SHEUnified.Group19.Triangle.white_local_full
#check @SHEUnified.Group19.Triangle.marked_local_full
#print axioms SHEUnified.Group19.Triangle.marked_local_full

