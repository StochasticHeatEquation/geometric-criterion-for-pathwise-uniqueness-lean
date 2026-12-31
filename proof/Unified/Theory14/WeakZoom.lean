import Unified.Theory14.WeakZoomDefect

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
variable {d : Stable.Index}

theorem white_weak_zoom_restart {N : WhiteNoise P F}
    (sx : Gaussian.WeakSolution N γ μ X u)
    (hm : μ ≠ 0) (hp : 0 < ρ) (hu : ρ < 1/2)
    (mf : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (eig : ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ ν,
      unitQ (Shift.whiteKernel.{v} sx.admissible) (scaling 2 γ) r Φ ν = r^ρ * Φ ν) :
    restartInput P F Φ X (scaling 2 γ) ρ :=
  weak_zoom_restart (P := P) (F := F) (X := X) (u := u) (γ := γ) (α := 2)
    (K := Shift.whiteKernel.{v} sx.admissible) (.inl ⟨N,sx,rfl,rfl⟩) hm hp hu mf dom eig

theorem white_weak_zoom_defect_decay {N : WhiteNoise P F}
    (sx : Gaussian.WeakSolution N γ μ X u) (sy : Gaussian.WeakSolution N γ μ Y z)
    (hm : μ ≠ 0) (hp : 0 < ρ) (hu : ρ < 1/2)
    (mf : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (eig : ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ ν,
      unitQ (Shift.whiteKernel.{v} sx.admissible) (scaling 2 γ) r Φ ν = r^ρ * Φ ν)
    (wx : ZoomWindows P X (scaling 2 γ) ρ) (wy : ZoomWindows P Y (scaling 2 γ) ρ) :
    ZoomDefectDecay P F Φ X Y (scaling 2 γ) ρ :=
  weak_zoom_defect_decay (P := P) (F := F) (X := X) (Y := Y) (u := u) (z := z)
    (γ := γ) (α := 2) (K := Shift.whiteKernel.{v} sx.admissible)
    (.inl ⟨N,sx,sy,rfl,rfl⟩) hm hp hu mf dom eig wx wy

theorem jump_weak_zoom_restart {N : Stable.MarkedPRM d P F}
    (sx : Stable.LocalWeakSolution N γ μ X u)
    (hm : μ ≠ 0) (hp : 0 < ρ) (hu : ρ < 1/2)
    (mf : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (eig : ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ ν,
      unitQ (Shift.jumpKernel.{v} (b := d) sx.admissible) (scaling d.val γ) r Φ ν = r^ρ * Φ ν) :
    restartInput P F Φ X (scaling d.val γ) ρ :=
  weak_zoom_restart (P := P) (F := F) (X := X) (u := u) (γ := γ) (α := d.val)
    (K := Shift.jumpKernel.{v} (b := d) sx.admissible) (.inr ⟨d,N,sx,rfl,rfl⟩) hm hp hu mf dom eig

theorem jump_weak_zoom_defect_decay {N : Stable.MarkedPRM d P F}
    (sx : Stable.LocalWeakSolution N γ μ X u) (sy : Stable.LocalWeakSolution N γ μ Y z)
    (hm : μ ≠ 0) (hp : 0 < ρ) (hu : ρ < 1/2)
    (mf : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (eig : ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ ν,
      unitQ (Shift.jumpKernel.{v} (b := d) sx.admissible) (scaling d.val γ) r Φ ν = r^ρ * Φ ν)
    (wx : ZoomWindows P X (scaling d.val γ) ρ) (wy : ZoomWindows P Y (scaling d.val γ) ρ) :
    ZoomDefectDecay P F Φ X Y (scaling d.val γ) ρ :=
  weak_zoom_defect_decay (P := P) (F := F) (X := X) (Y := Y) (u := u) (z := z)
    (γ := γ) (α := d.val) (K := Shift.jumpKernel.{v} (b := d) sx.admissible)
    (.inr ⟨d,N,sx,sy,rfl,rfl⟩) hm hp hu mf dom eig wx wy

end Unified.Theory14
