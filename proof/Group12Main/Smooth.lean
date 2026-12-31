import Group12Main.FiniteSlice
import ZoomBridge.Chart
import ZoomBridge.Uniform

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped Topology NNReal ENNReal
open Unified.Local17 Unified.Local17.Physical
namespace SHEUnified.Group12.Slice
variable {K : Law} {α γ b : ℝ}

theorem actual_compact (a : actualLaw.{0} K α γ) (hb : b ∈ Ioo (0:ℝ) 1) :
    CompactImage K (powerIndex α γ) b := by
  intro x y tx S cs sx sy A ε f mf bd he
  exact actual_uniform a hb tx cs sx sy f mf bd he

theorem actual_image (a : actualLaw.{0} K α γ) (hb : b ∈ Ioo (0:ℝ) 1) :
    ImageModulus K (powerIndex α γ) b :=
  image_modulus a hb (actual_compact a hb)

theorem actual_tests (a : actualLaw.{0} K α γ) (hb : b ∈ Ioo (0:ℝ) 1) :
    testSmoothing (transition K (powerIndex α γ) b) (1/8) :=
  tests_of_image a hb (actual_image a hb)

def ZoomSmoothing (K : Law) (k b : ℝ) : Prop :=
  UniformShort K k b ∧ Smoothing (transition K k b) V (modulus Y cost (1/8)) ∧
    ImageModulus K k b ∧ testSmoothing (transition K k b) (1/8)

theorem zoom_smoothing (a : actualLaw.{0} K α γ) (hb : b ∈ Ioo (0:ℝ) 1)
    (surv : localSurvival K (powerIndex α γ) b) :
    ZoomSmoothing K (powerIndex α γ) b :=
  ⟨uniform_short a hb,ZoomBridge.smoothing_all a hb surv,actual_image a hb,actual_tests a hb⟩

/-- The family and its physical survival estimate must concern the same pair. -/
theorem zoom_smoothing_original {i : Option Unified.Stable.Index}
    (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1)
    (w : OrderedWeakFamily.{0} i γ) (occ : originalSurvival w) :
    ∀ b ∈ Ioo (0:ℝ) 1,
      ZoomSmoothing (orderedKernel.{0} i hg) (powerIndex (orderedAlpha i) γ) b :=
  fun _ hb => zoom_smoothing (ordered_actual.{0} hg) hb
    (ordered_local_survival hg w occ hb)

end SHEUnified.Group12.Slice
end
#check @SHEUnified.Group12.Slice.actual_compact
#print axioms SHEUnified.Group12.Slice.actual_compact
#check @SHEUnified.Group12.Slice.actual_image
#print axioms SHEUnified.Group12.Slice.actual_image
#check @SHEUnified.Group12.Slice.actual_tests
#print axioms SHEUnified.Group12.Slice.actual_tests
#check @SHEUnified.Group12.Slice.uniform_short
#print axioms SHEUnified.Group12.Slice.uniform_short
#check @SHEUnified.Group12.Slice.zoom_smoothing
#print axioms SHEUnified.Group12.Slice.zoom_smoothing
#check @SHEUnified.Group12.Slice.zoom_smoothing_original
#print axioms SHEUnified.Group12.Slice.zoom_smoothing_original
