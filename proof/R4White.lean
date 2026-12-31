import R4Raw
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Unified
open scoped NNReal ENNReal BoundedContinuousFunction
open SHEClosed.Actual SHEClosed.Actual.Tight Unified.Local16 Unified.Local17
namespace DotCM.Fields
open DotCM.Mix Unified.Theory15.AfterCut
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {a γ : ℝ} {X Y Z : Paths.Process Ω} {u v : Paths.Field Ω}

open G23.JointLaw (WhiteData whiteRecord white_meas WhiteLaw)
open SHEUnified.Group22.PathReader (leftDensity)
attribute [local instance] Strong.cad_standard
variable [IsProbabilityMeasure P] (W : WhiteNoise P F) [F.IsComplete P] [F.IsRightContinuous]
    {ξ : ℝ} {ρ : Measure WhiteData} [IsProbabilityMeasure ρ] {K : Strong.Laws WhiteData} [IsMarkovKernel K]
    {r : Strong.Reader WhiteData} {s h : ℝ≥0} {x : ℝ} {w : WhiteData → ℝ}

theorem white_spatial (hξ : 0 < ξ) (hγ : 1/(2:ℝ) ≤ γ ∧ γ < 1)
    (hr : Strong.RepresentsFamily (WhiteLaw.{0} (whole hξ).regular γ) ρ K r)
    (μ : Strong.State) (hh : 0 < h) (mw : Measurable[arrayPast W s] w) :
    let k := Physical.powerIndex 2 γ
    let Z := whiteRecord W
    let D := edit (physical s h x) ∘ Z
    let z := fun e => r (μ,e)
    let A := {ω | 0 < w (Z ω)}
    let U := read s h k x (z ∘ Z)
    let V := read s h k x (z ∘ D)
    (∀ᵐ ω ∂P, ω ∈ A → Order s (z ∘ Z) (z ∘ D) ω) →
    SpatialData P (originalZoom F s hh) γ (relative W r μ s h k x w)
      (field A U V) (coeff A (zoomFixed (whole hξ) hh k x) γ U V) := by
  intro k Z D z A U V ho
  have sol := Strong.realize_white W μ (b:=whole hξ) (admissible hγ) hr
  have mZ : MeasurePreserving Z P (P.map Z) := ⟨white_meas W,rfl⟩
  have mD := (edit_qmp W (physical s h x) (physical_bounds s hh x).1).comp
    mZ.quasiMeasurePreserving
  have hA : MeasurableSet[F s] A :=
    measurableSet_lt measurable_const (mw.comp (array_known W s))
  have hd : Adapted F (Strong.track (z ∘ D)) := by
    intro t
    exact ((state_known W hξ hγ hr μ t).comp (edit_past W t (physical s h x))).comp (array_known W t)
  obtain ⟨M,_,hM⟩ := Theory15.white_mild_after_cut
    (zoom_white_path (W:=W) (b:=whole hξ) hh x sol) (s/h) (s/h+1)
  refine pair_raw (whole hξ) (by linarith [hγ.1]) hγ.2.le hh hA mZ.measurable mD
    (z:=z) (hr.measurable.comp measurable_prodMk_left) sol.data.adapted hd sol.data.leftDensity ?_ ?_ ho
  · filter_upwards [hM] with ω hω
    exact hω.1.2.1.choose
  intro t ω
  let B := atState r μ (s+h*t)
  exact ⟨restricted w B (B ∘ edit (physical s h x)) (Z ω),rfl,rfl⟩

end DotCM.Fields
#check @DotCM.Fields.white_spatial
#print axioms DotCM.Fields.white_spatial
