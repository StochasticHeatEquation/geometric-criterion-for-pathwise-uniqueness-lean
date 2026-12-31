import R4Path
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Unified
open scoped NNReal ENNReal BoundedContinuousFunction
open SHEClosed.Actual SHEClosed.Actual.Tight Unified.Local16 Unified.Local17
namespace DotCM.Fields
open DotCM.Mix Unified.Theory15.AfterCut
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {a γ : ℝ} {X Y Z : Paths.Process Ω} {u v : Paths.Field Ω}

open SHEUnified.Group22.PathReader DotCMCompact.SignedMild
variable {s h : ℝ≥0} {k x : ℝ} {z z' : Ω → Strong.Cad} {A : Set Ω}
def Order (s : ℝ≥0) (z z' : Ω → Strong.Cad) (ω : Ω) : Prop :=
  ∀ t, ((z ω).val (s+t)).toMeasure ≤ ((z' ω).val (s+t)).toMeasure

theorem read_pred (s : ℝ≥0) (hh : 0 < h) (k x : ℝ)
    (hz : Adapted F (Strong.track z)) :
    Paths.PredictableField (originalZoom F s hh).predictable (read s h k x z) := by
  have hm : Adapted (Shift.filtration (τ:=fun _ => s) (Strong.at_stop F s)) (cut s z) := by
    intro t
    rw [Shift.const]
    exact hz (s+t)
  exact Zoom.field_predictable hh k x (predictable hm)

theorem view_cad (s : ℝ≥0) (hh : 0 < h) (k x : ℝ) (z : Ω → Strong.Cad) :
    ∀ᵐ ω ∂P, IsCadlag (fun t => view s h k x z t ω) :=
  ae_of_all _ fun ω => Zoom.Jump.cadlag hh k x (X:=cut s z) (w:=ω) (Strong.tail s (z ω)).property

theorem read_left (s : ℝ≥0) (hh : 0 < h) (k x : ℝ)
    (hz : Adapted F (Strong.track z))
    (hl : Paths.RepresentsLeft P (Strong.track z) (leftDensity (Strong.track z))) :
    Paths.RepresentsLeft P (view s h k x z) (read s h k x z) := by
  have hm : Adapted (Shift.filtration (τ:=fun _ => s) (Strong.at_stop F s)) (cut s z) := by
    intro t
    rw [Shift.const]
    exact hz (s+t)
  exact zoom_left hh k x (ae_of_all _ fun ω => (Strong.tail s (z ω)).property)
    (predictable hm) (cut_left s hl)

theorem pair_spatial (b : Strong.Fixed a) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (hh : 0 < h) (hA : MeasurableSet[F s] A)
    (hz : Adapted F (Strong.track z)) (hz' : Adapted F (Strong.track z'))
    (hl : Paths.RepresentsLeft P (Strong.track z) (leftDensity (Strong.track z)))
    (hl' : Paths.RepresentsLeft P (Strong.track z') (leftDensity (Strong.track z')))
    (hsq : ∀ᵐ ω ∂P, Sq s h k x (z' ω))
    (ho : ∀ᵐ ω ∂P, ω ∈ A → Order s z z' ω) :
    SpatialData P (originalZoom F s hh) γ (selected A (view s h k x z) (view s h k x z'))
      (field A (read s h k x z) (read s h k x z'))
      (coeff A (zoomFixed b hh k x) γ (read s h k x z) (read s h k x z')) := by
  have hm : MeasurableSet[originalZoom F s hh 0] A := by
    rwa [originalZoom_time,mul_zero,add_zero]
  exact spatial _ hg hg' hm (view_cad s hh k x z) (view_cad s hh k x z')
    (read_pred s hh k x hz) (read_pred s hh k x hz')
    (read_left s hh k x hz hl) (read_left s hh k x hz' hl')
    (zoom_order hh k x (X:=cut s z) (Y:=cut s z') ho)
    (hsq.mono fun ω hω => cut_square hh s k x z' ω hω)

end DotCM.Fields
#check @DotCM.Fields.read_pred
#print axioms DotCM.Fields.read_pred
#check @DotCM.Fields.view_cad
#print axioms DotCM.Fields.view_cad
#check @DotCM.Fields.read_left
#print axioms DotCM.Fields.read_left
#check @DotCM.Fields.pair_spatial
#print axioms DotCM.Fields.pair_spatial
