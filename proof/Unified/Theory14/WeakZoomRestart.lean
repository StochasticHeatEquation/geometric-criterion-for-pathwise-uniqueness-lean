import Unified.Theory14.WeakZoomInput

/-! The marginal conditional laws are on the original filtration.
No estimate uniform over a time window is needed for this step. -/
noncomputable section
open MeasureTheory Filter Set SheTheorem CriticalGeometry
open scoped NNReal ENNReal Topology
namespace Unified.Theory14
open SHEClosed.Joint (scaling)

universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {X Y : Paths.Process Ω} {u z : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    {K : Local17.Physical.Law} {α γ ρ : ℝ} {Φ : FiniteMeasure ℝ → ℝ}

/-- All positive pairs of scales, including a restart at time zero. -/
theorem weak_zoom_conditional (sol : BoundarySolution P F K α γ μ X u)
    (hm : μ ≠ 0) (_hp : 0 < ρ) (_hu : ρ < 1/2)
    (mf : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (eig : ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ ν,
      unitQ K (scaling α γ) r Φ ν = r^ρ * Φ ν)
    {h w l : ℝ} (hh : 0 < h) (hw : h ≤ w) (hl : w ≤ l) (x : ℝ) :
    Integrable (atZoom Φ X (scaling α γ) h l x) P ∧
    P[atZoom Φ X (scaling α γ) h l x | F (l-w).toNNReal] =ᵐ[P]
      fun ω => (h/w)^ρ * atZoom Φ X (scaling α γ) w l x ω := by
  have pw := hh.trans_le hw
  obtain ⟨data,scaleLaw,_⟩ := sol.data hm (pw.trans_le hl)
  have i := dominatedObservation data.1.adapted data.1.initial data.2.2.2 mf dom
    hh (scaling α γ) l x
  have cp := zoomConditional (k := scaling α γ) data.1.adapted data.2.2.1
    scaleLaw mf hh hw hl x i
  refine ⟨i,cp.trans (ae_of_all _ fun ω => ?_)⟩
  exact eig (h/w) (div_pos hh pw) ((div_le_one pw).mpr hw) _

/-- The restart component of CriticalGeometry.singleInputs. -/
theorem weak_zoom_restart (sol : BoundarySolution P F K α γ μ X u)
    (hm : μ ≠ 0) (hp : 0 < ρ) (hu : ρ < 1/2)
    (mf : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (eig : ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ ν,
      unitQ K (scaling α γ) r Φ ν = r^ρ * Φ ν) :
    restartInput P F Φ X (scaling α γ) ρ := by
  intro h l x hh hl
  exact (weak_zoom_conditional sol hm hp hu mf dom eig hh
    (show h ≤ 402*h by linarith) hl x).2

end Unified.Theory14
