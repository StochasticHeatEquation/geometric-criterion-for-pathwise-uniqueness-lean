import Unified.Local16.True
import Unified.Local16.Gap

/-! The root-clock estimate from regularized-bounds suffices for the
true mass martingale. Both starts are on the same filtered PRM. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Couple
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ : ℝ} [F.IsComplete P] [F.IsRightContinuous]

def RootBound (a : Index) (P : Measure Ω) (A : Set ℝ) (ξ γ : ℝ) (u : Paths.Field Ω) :=
  ∀ T, (∫⁻ ω, amplitudeClock a (fun w s y => shifted A ξ γ y (u s w y))
    0 T ω ^ (1 / a.val) ∂P) < ∞

theorem mass_martingale (hA : Bornology.IsBounded A)
    (hx : JumpEquation D (shifted A ξ γ) μ X u) (hu : RootBound a P A ξ γ u) :
    Martingale (fun t ω => ((X t ω).mass : ℝ)) F P := by
  have hi : Compensated D (driver (fun w s y => shifted A ξ γ y (u s w y))) (massNoise X μ) := by
    have hg : driver (fun w s y => shifted A ξ γ y (u s w y)) =
        markTest (shifted A ξ γ) u (fun _ => 1) := by
      funext z
      simp only [driver,markTest,testField,one_mul]
    rw [hg]
    exact constant_equation hA hx
  have he : (fun t ω => ((X t ω).mass : ℝ)) =
      massNoise X μ + (fun _ _ => (μ.mass : ℝ)) := by
    funext t ω
    simp only [massNoise,Pi.add_apply,sub_add_cancel]
  rw [he]
  exact (root_martingale hi hu).add (martingale_const F P _)

theorem mass_difference_martingale (hA : Bornology.IsBounded A)
    (hx : JumpEquation D (shifted A ξ γ) μ X u) (hy : JumpEquation D (shifted A ξ γ) ν Y v)
    (hu : RootBound a P A ξ γ u) (hv : RootBound a P A ξ γ v) :
    Martingale (fun t ω => massDifference X Y ω t) F P :=
  (mass_martingale hA hx hu).sub (mass_martingale hA hy hv)

end Unified.Local16
