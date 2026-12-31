import R4Law
import R4Match
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Unified
open scoped NNReal ENNReal BoundedContinuousFunction
open SHEClosed.Actual SHEClosed.Actual.Tight Unified.Local16 Unified.Local17
namespace DotCM.Fields
open DotCM.Mix Unified.Theory15.AfterCut
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {a γ : ℝ} {X Y Z : Paths.Process Ω} {u v : Paths.Field Ω}

open SHEUnified.Group22.PathReader Classical
variable {E : Type*} [MeasurableSpace E] {s h : ℝ≥0} {k x : ℝ}
    {Z D : Ω → E} {z : E → Strong.Cad} {A : Set Ω}

theorem pair_raw (b : Strong.Fixed a) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (hh : 0 < h) (hA : MeasurableSet[F s] A)
    (mZ : Measurable Z) (mD : QuasiMeasurePreserving D P (P.map Z)) (mz : Measurable z)
    (hz : Adapted F (Strong.track (z ∘ Z))) (hz' : Adapted F (Strong.track (z ∘ D)))
    (hl : Paths.RepresentsLeft P (Strong.track (z ∘ Z)) (leftDensity (Strong.track (z ∘ Z))))
    (hs : ∀ᵐ ω ∂P, MemLp (ClockRoot.realField
      (Zoom.field h k x (leftDensity (Strong.track (z ∘ Z)))) ω) 2 (slab (s/h) (s/h+1)))
    (hD : ∀ t ω, ∃ m : State, X t ω = Physical.focus h k x m ∧
      m.toMeasure = if ω ∈ A ∧ (cut s (z ∘ Z) (h*t) ω).toMeasure ≤
        (cut s (z ∘ D) (h*t) ω).toMeasure then
        (cut s (z ∘ D) (h*t) ω).toMeasure - (cut s (z ∘ Z) (h*t) ω).toMeasure else 0)
    (ho : ∀ᵐ ω ∂P, ω ∈ A → Order s (z ∘ Z) (z ∘ D) ω) :
    SpatialData P (originalZoom F s hh) γ X
      (field A (read s h k x (z ∘ Z)) (read s h k x (z ∘ D)))
      (coeff A (zoomFixed b hh k x) γ (read s h k x (z ∘ Z)) (read s h k x (z ∘ D))) :=
  replace (matched hh hD ho)
    (pair_spatial b hg hg' hh hA hz hz' hl (left_pull mD (left_law mZ mz hl))
      (mD.ae (square_law mZ mz hs)) ho)

end DotCM.Fields
#check @DotCM.Fields.pair_raw
#print axioms DotCM.Fields.pair_raw
