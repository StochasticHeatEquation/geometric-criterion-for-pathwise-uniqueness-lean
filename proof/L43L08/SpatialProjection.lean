import R4Raw
import L43L08.Paths

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Unified
open scoped NNReal ENNReal BoundedContinuousFunction
open SHEClosed.Actual SHEClosed.Actual.Tight Unified.Local16 Unified.Local17
namespace DotCM.Fields
open DotCM.Mix Unified.Theory15.AfterCut DotCM.Order43
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
open SHEUnified.Group22.PathReader (leftDensity)
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {A : Set Ω}
    {E : Type*} [MeasurableSpace E] {s : ℝ≥0} {Z D : Ω → E} {z : E → Strong.Cad}

/-- The strips can start at the physical cut at which both paths restart. -/
theorem order_of_cut_strips43 (s : ℝ≥0) (mZ : Measurable Z)
    (mD : QuasiMeasurePreserving D P (P.map Z)) (mz : Measurable z)
    (hl : Paths.RepresentsLeft P (Strong.track (z ∘ Z)) (leftDensity (Strong.track (z ∘ Z))))
    (h : Strips P A (leftDensity (cut s (z ∘ Z))) (leftDensity (cut s (z ∘ D)))) :
    ∀ᵐ ω ∂P, ω ∈ A → Order s (z ∘ Z) (z ∘ D) ω := by
  have hl' := left_pull mD (left_law mZ mz hl)
  exact event_paths (X := cut s (z ∘ Z)) (Y := cut s (z ∘ D))
    (ae_of_all _ fun ω => (Strong.tail s (z (Z ω))).property)
    (ae_of_all _ fun ω => (Strong.tail s (z (D ω))).property)
    (cut_left s hl) (cut_left s hl') h

/-- The version used with unshifted, physical-noise equations. -/
theorem order_of_strips43 (s : ℝ≥0) (mZ : Measurable Z)
    (mD : QuasiMeasurePreserving D P (P.map Z)) (mz : Measurable z)
    (hl : Paths.RepresentsLeft P (Strong.track (z ∘ Z)) (leftDensity (Strong.track (z ∘ Z))))
    (h : Strips P A (leftDensity (Strong.track (z ∘ Z))) (leftDensity (Strong.track (z ∘ D)))) :
    ∀ᵐ ω ∂P, ω ∈ A → Order s (z ∘ Z) (z ∘ D) ω := by
  have hl' := left_pull mD (left_law mZ mz hl)
  have ht := event_paths (X := Strong.track (z ∘ Z)) (Y := Strong.track (z ∘ D))
    (ae_of_all _ fun ω => (z (Z ω)).property)
    (ae_of_all _ fun ω => (z (D ω)).property) hl hl' h
  exact ht.mono fun _ hω ha t => hω ha (s+t)

end DotCM.Fields
