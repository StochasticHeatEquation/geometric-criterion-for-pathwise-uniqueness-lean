import SHEUnified.R3.SimultaneousKilled
import SHEUnified.R3.ZeroExterior

open MeasureTheory ProbabilityTheory Set Unified.Theory14 Unified.Theory14.Dual
open scoped NNReal
noncomputable section
namespace SHEUnified.R3

/-- Nonexplosion of the lattice dual. The only inputs are the finite
domain, numerical parameters, binary site coefficients and the positive
measure with finite first moment above the cutoff. The probability space,
usual filtration, driving measures, deterministic flow and all chains
are provided by the conclusion.

The record is shared across starts and times. Positive-axis restriction
has intensity dt × (κ restricted to [ε,∞)) × da on every bounded time
interval. StrongFamily.paths uses a common event for arbitrary initial
profiles and the entire time axis. GlobalDynamics specifies the drift,
the exact accepted marks and their increments, and local finiteness. -/
theorem nonexplosive_lattice_dual (D : Finset ℤ) (l α ε : ℝ)
    (hl : 0 < l) (hα : 1 < α) (hε : 0 < ε) (e : ℤ → ℝ)
    (he : ∀ i ∈ D, e i = 0 ∨ e i = 1) (κ : Measure ℝ)
    (hκ : Integrable (fun z => z) (κ.restrict (Ici ε))) :
    let L : Model D := ⟨l,ε,α,hl,hε,hα,e,he,κ,hκ⟩
    let δ := endless L
    let P := Source.Lift.prob D δ
    let Y := Source.Lift.projection D δ
    let F := Source.Lift.usual P
      (Source.Lift.recorded (Source.Lift.projection_preserving D δ).measurable)
    let N := Source.Lift.driver Y
    DeterministicLaw L (killedFlow L) ∧ IsProbabilityMeasure P ∧ P.IsComplete ∧
      F.IsComplete P ∧ F.IsRightContinuous ∧
      (∀ t, Indep (F t) (Source.Lift.later Y t) P) ∧
      CommonDriver L P F N ∧
      (∀ T, SitePRM P L T (positive (window T N))) ∧
      ∃ V W, StrongFamily L P F N V W := by
  let L : Model D := ⟨l,ε,α,hl,hε,hα,e,he,κ,hκ⟩
  obtain ⟨hP,hF,hR,hI,C,h⟩ := canonical_killed_family L
  exact ⟨deterministic_law L,inferInstance,hP,hF,hR,hI,C,fun T => (C.axis T).toSite,h⟩

end SHEUnified.R3
