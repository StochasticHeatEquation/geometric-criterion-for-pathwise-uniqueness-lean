import Unified.Theory13.Horizon
import Unified.Theory14.SourceCompensation
import Unified.Theory14.UsualCompensation

open MeasureTheory Set Unified.Theory13 Unified.Theory14
open scoped NNReal ENNReal

noncomputable section
namespace SHEUnified.R3

variable {D : Finset ℤ} (L : Dual.Model D) (T : ℝ≥0)

/-- Use the full axis for compensation, including when the actual jump
rule only observes strictly positive thresholds. -/
theorem source_compensator :
    ∀ i ∈ D, HasCompensator (Source.law D (Dual.fullIntensity L T))
      (Source.history D) (clock T) (L.κ.restrict (Ici L.ε)) (Source.noise D i) :=
  fun i hi => Source.has_compensator L T i hi

variable {Ω : Type*} [m : MeasurableSpace Ω]
section
variable {Q : Measure Ω}
    [IsProbabilityMeasure Q] [Q.IsComplete] {Y : Ω → Source.Space D}

theorem lift_compensator
    (hy : MeasurePreserving Y Q (Source.law D (Dual.fullIntensity L T))) :
    ∀ i ∈ D, HasCompensator Q (Source.Lift.usual Q (Source.Lift.recorded hy.measurable))
      (clock T) (L.κ.restrict (Ici L.ε)) (Source.Lift.driver Y i) :=
  fun i hi => Source.Lift.has_compensator hy i hi

end

/-- First-moment version of the real-valued cancellation at one site. -/
theorem compensate_site {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    {N : Ω → Measure Unified.Theory13.Point} {q : ℝ≥0 × Ω → ℝ} {B : ℝ}
    (hN : HasCompensator P F (clock T) (L.κ.restrict (Ici L.ε)) N)
    (hq : Measurable[F.predictable] q) (hb : ∀ p, 0 ≤ q p ∧ q p ≤ B) :
    (∀ᵐ ω ∂P, raw N (accepted q) ω < ∞) ∧
    Integrable (fun ω => (raw N (accepted q) ω).toReal) P ∧
    Integrable (loss (clock T) (∫ z in Ici L.ε, z ∂L.κ) q) P ∧
    (∫ ω, (raw N (accepted q) ω).toReal ∂P) =
      ∫ ω, loss (clock T) (∫ z in Ici L.ε, z ∂L.κ) q ω ∂P := by
  have hz : ∀ᵐ z ∂L.κ.restrict (Ici L.ε), 0 ≤ z :=
    (ae_restrict_mem measurableSet_Ici).mono fun _ h => L.hε.le.trans h
  exact compensate (b := ∫ z in Ici L.ε, z ∂L.κ) hN L.moment hz rfl hq hb

end SHEUnified.R3

