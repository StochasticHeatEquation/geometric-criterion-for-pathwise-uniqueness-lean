import Unified.Local16.Ordered
import Unified.Local16.Constant
import Unified.MildStableRisk

/-! Constant-test dynamics for the ordered mass difference.
Both stochastic integrals are with respect to D, including the same
literal counting measure in their finite-window primitives. -/
open MeasureTheory Set Filter Topology Unified.Stable Unified.Couple
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ : ℝ}

def gapMark (A : Set ℝ) (ξ γ : ℝ) (u v : Paths.Field Ω) (z : Ω × Point) :=
  regularGap A ξ γ u v z.1 z.2.1 z.2.2.1 * max z.2.2.2 0

def gapNoise (X Y : Paths.Process Ω) (μ ν : FiniteMeasure ℝ) (t : ℝ≥0) (ω : Ω) :=
  massDifference X Y ω t - ((μ.mass : ℝ) - (ν.mass : ℝ))

theorem gap_equation [F.IsComplete P] [F.IsRightContinuous] (hA : Bornology.IsBounded A)
    (hx : JumpEquation D (shifted A ξ γ) μ X u) (hy : JumpEquation D (shifted A ξ γ) ν Y v) :
    Compensated D (gapMark A ξ γ u v) (gapNoise X Y μ ν) := by
  have hg : gapMark A ξ γ u v = markTest (shifted A ξ γ) u (fun _ => 1) -
      markTest (shifted A ξ γ) v (fun _ => 1) := by
    funext z
    simp only [gapMark,regularGap,markTest,testField,Pi.sub_apply,one_mul,sub_mul]
  have he : gapNoise X Y μ ν = massNoise X μ - massNoise Y ν := by
    funext t ω
    simp only [gapNoise,massDifference,massNoise,Pi.sub_apply]
    ring
  rw [hg,he]
  exact (constant_equation hA hx).sub (constant_equation hA hy)

theorem gap_clock [F.IsComplete P] [F.IsRightContinuous] (hA : Bornology.IsBounded A)
    (hx : JumpEquation D (shifted A ξ γ) μ X u) (hy : JumpEquation D (shifted A ξ γ) ν Y v) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
      (∫⁻ s in Ioc 0 T, ∫⁻ y, ‖regularGap A ξ γ u v ω s y‖ₑ ^ a.val
        ∂volume ∂((volume : Measure ℝ).comap NNReal.toReal)) < ∞ := by
  have hi := gap_equation hA hx hy
  have hm (ω) := hi.predictable.measurable.comp (measurable_prodMk_left (x := ω))
  have h := (localCost_iff_amplitude (H := regularGap A ξ γ u v) a hm).mp hi.localCost
  filter_upwards [ae_all_iff.mpr fun n : ℕ => h (n : ℝ≥0)] with ω hw
  intro T
  obtain ⟨n,hn⟩ := exists_nat_gt T
  exact lt_of_le_of_lt (lintegral_mono_set (Ioc_subset_Ioc_right hn.le)) (hw n)

end Unified.Local16
