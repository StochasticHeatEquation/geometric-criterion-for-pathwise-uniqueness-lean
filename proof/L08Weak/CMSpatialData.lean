import L08Weak.CMFieldClock

/-! Only the left-density and path regularity evidence. Adaptedness and
the initial state will come from the actual array maps. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified
open scoped NNReal ENNReal RealInnerProductSpace Unified.Theory15.AfterCut Unified.Conv
namespace DotCM.Mix
open Unified.Theory15.AfterCut SHEUnified.Group11

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {H : ℝ≥0 → Ω → ℝ → ℝ} {α : Stable.Index}
open DotCMCompact.SignedMild Unified.Mild Unified.Gaussian Unified.Stable
open scoped BoundedContinuousFunction
variable {q γ a : ℝ} {S : Kernel Ω Source.Z} {X : Paths.Process Ω} {u : Paths.Field Ω}

structure SpatialData (P : Measure Ω) (F : Filtration ℝ≥0 m) (γ : ℝ)
    (X : Paths.Process Ω) (u : Paths.Field Ω) (H : ℝ≥0 → Ω → ℝ → ℝ) : Prop where
  cadlag : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω)
  pred : Paths.PredictableField F.predictable u
  left : ∀ᵐ p ∂P.prod (volume.restrict (Ioc (0:ℝ) 1)),
    FiniteMeasure.toMeasure (Function.leftLim (fun t => X t p.1) p.2.toNNReal) =
      Paths.densityMeasure (u p.2.toNNReal p.1)
  amplitude : ∀ᵐ ω ∂P, ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) 1),
    ∀ᵐ y ∂volume, |H s.toNNReal ω y| ≤ (u s.toNNReal ω y : ℝ)^γ
  coeff : Tail.Pred F H
  square : ∀ᵐ ω ∂P, MemLp (realD (realField u) ω) 2 (slab 0 1)

theorem make_field (ha : 0 < a) (hg : 0 ≤ γ) (hj : 1 ≤ a*γ) (hj' : a*γ ≤ 2)
    (ad : Adapted F X) (hz : ∀ᵐ ω ∂P, X 0 ω = 0)
    (d : SpatialData P F γ X u H) : FieldCore P F a γ X u H :=
  field_core ha hg hj hj' ⟨ad,d.cadlag,hz,d.pred,d.left,d.amplitude,d.coeff,d.square⟩

end DotCM.Mix
#check @DotCM.Mix.make_field
#print axioms DotCM.Mix.make_field
