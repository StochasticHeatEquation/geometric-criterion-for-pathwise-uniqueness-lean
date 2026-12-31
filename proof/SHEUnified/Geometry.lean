import SHEUnified.Existence
import Unified.ResolveMarginal
import StageKernel

/-! Keep the stage approximation and square estimate on the same kernel.
Only its marginal property is supplied by the Foundation theorem. -/
open MeasureTheory SheTheorem ProbabilityTheory Unified SHEClosed.Actual SHEClosed.Joint
open scoped NNReal
namespace SHEUnified
open CriticalGeometry
universe u v
local notation "FM" => FiniteMeasure ℝ
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {W : WhiteNoise P F} {a : Stable.Index} {D : Stable.MarkedPRM a P F}
    {μ : FM} {X : Paths.Process Ω} {w : Paths.Field Ω}
    {Φ : FM → ℝ} {γ T M : ℝ}

theorem gaussian_splice (δ : Stable.Index) (hμ : μ ≠ 0)
    (h : Gaussian.WeakSolution W γ μ X w)
    (mΦ : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (bounds : ∀ r : ℝ, 0 < r → r ≤ T/2 →
      stageApproximation.{v} δ (fun _ => Limit.atomic δ) 2 γ (r/2).toNNReal
        (Shift.whiteKernel.{u} h.admissible (r/2).toNNReal) ∧
      kernelSquare (Shift.whiteKernel.{u} h.admissible (r/2).toNNReal) Φ (scaling 2 γ) r M) :
    spliceInput P F Φ X (scaling 2 γ) T := by
  apply whiteSplice (δ := δ) (M := M) ((Regularity.gaussian_iff hμ).mpr h) mΦ dom
  intro r hr hs
  exact ⟨Shift.whiteKernel.{u} h.admissible (r/2).toNNReal, inferInstance,
    Shift.white_marginal h.admissible (r/2).toNNReal Ω, bounds r hr hs⟩

theorem stable_splice (hμ : μ ≠ 0) (h : Stable.LocalWeakSolution D γ μ X w)
    (mΦ : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (bounds : ∀ r : ℝ, 0 < r → r ≤ T/2 →
      stageApproximation.{v} a (fun _ => Limit.truncated a) a.val γ (r/2).toNNReal
        (Shift.jumpKernel.{u} (b := a) h.admissible (r/2).toNNReal) ∧
      kernelSquare (Shift.jumpKernel.{u} (b := a) h.admissible (r/2).toNNReal)
        Φ (scaling a.val γ) r M) :
    spliceInput P F Φ X (scaling a.val γ) T := by
  apply jumpSplice (M := M) ((Regularity.stable_iff hμ).mpr h) mΦ dom
  intro r hr hs
  exact ⟨Shift.jumpKernel.{u} (b := a) h.admissible (r/2).toNNReal, inferInstance,
    Shift.jump_marginal (b := a) h.admissible (r/2).toNNReal Ω, bounds r hr hs⟩

end SHEUnified
