import DotL11Signal

open MeasureTheory ProbabilityTheory Filter Set Topology SheTheorem
open Unified Unified.Local16 Unified.Laplace30 Unified.Laplace30.Coarse
open scoped NNReal ENNReal
noncomputable section
namespace DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt

variable {Ω : Type*} {α γ K e R s : ℝ} {r : Regularization α}
    {a : Paths.Field Ω}

open SHEClosed.Actual (amplitude)

/-- At positive s the analytic expression equals exactly the generator
specified in the paper, evaluated on the same physical regularized field
and original coefficient. The only excluded spatial points are ±R. -/
theorem coarse_drift_exact (hR : 0 < R) (hs : 0 < s) (hg : 0 < γ)
    (t : ℝ≥0) (ω : Ω) :
    (∫ y, drift r.D r.ξ α γ K e R s (fun x => (a t ω x : ℝ)) y) =
      ∫ y, (a t ω y : ℝ) *
        (deriv (fun q => V K e R q y) s - (1/2:ℝ)*deriv (deriv (V K e R s)) y) +
        (amplitude r.scheme γ a t ω y : ℝ)^α * (V K e R s y)^α := by
  apply integral_congr_ae
  filter_upwards [no_join_mass R] with y hy
  rw [generator hR hs hy,amplitude_eq_active r hg]
  rfl

/-- Arbitrary assigned values of the second derivative at the two joins
leave the same drift integral. This statement permits atomic initial
measures, since the endpoint read is separate and the drift uses Lebesgue
measure, exactly as in the original statement. -/
theorem coarse_drift_join_irrelevant (hR : 0 < R) (hs : 0 < s) (hg : 0 < γ)
    (t : ℝ≥0) (ω : Ω) (q : ℝ → ℝ)
    (hq : ∀ y, |y| ≠ R → q y = deriv (deriv (V K e R s)) y) :
    (∫ y, drift r.D r.ξ α γ K e R s (fun x => (a t ω x : ℝ)) y) =
      ∫ y, (a t ω y : ℝ) *
        (deriv (fun v => V K e R v y) s - (1/2:ℝ)*q y) +
        (amplitude r.scheme γ a t ω y : ℝ)^α * (V K e R s y)^α := by
  rw [coarse_drift_exact (r:=r) (a:=a) hR hs hg t ω]
  apply integral_congr_ae
  filter_upwards [no_join_mass R] with y hy
  rw [hq y hy]

end DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt
#print axioms DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt.coarse_drift_exact
#print axioms DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt.coarse_drift_join_irrelevant
