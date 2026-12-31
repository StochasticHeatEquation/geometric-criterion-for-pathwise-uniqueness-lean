import KilledSolved45
import Unified.RenewWalsh
import Unified.RenewRectangle

/-! Deterministic cuts of the same W. Shift.white is identified on
rectangles and the local Walsh translation theorem is applied to the
segment whose left endpoint has been removed. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.DotTakeover.L44
open Unified Unified.Stable Unified.Theory10 Unified.Theory10.Window
open SHEUnified.R2
open Unified.Theory07.Killing (Wiener Wiener_brownian)
set_option maxHeartbeats 1400000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} {D : MarkedPRM a P F}
    {U : Set ℝ} {c u v : ℝ≥0 → Ω → ℝ → ℝ} {T s : ℝ≥0} {L : ℝ}
    {ξ : Law Ω} {X Y : ℝ≥0 → Law Ω} {G : Set (ℝ≥0 × ℝ)} {r : List Stage}
    {z : Stage} {A : Calendar45} {t : ℝ≥0} {W : WhiteNoise P F} {R : Noise45 Ω}

open RegularizedBounds (mass)
open Unified.Gaussian (pair)
open Unified.Resolve
open Unified.Theory10.Window

variable {H : ℝ≥0 → Ω → ℝ → ℝ} {I J : ℝ≥0 → Ω → ℝ} {V : Theory10.Window}
  {l : ℝ≥0}

omit m in
theorem cut_after45 (l t : ℝ≥0) (c u : ℝ≥0 → Ω → ℝ → ℝ) (f : ℝ≥0 × ℝ → ℝ) :
    Gaussian.after (fun _ => l) (integrand45 t c u f) = segment45 l t c u f := by
  funext s ω y
  by_cases h : l < s
  · have hp : 0 < s := lt_of_le_of_lt bot_le h
    simp [Gaussian.after,integrand45,segment45,h,hp]
  simp [Gaussian.after,segment45,h]

omit m in
theorem segment_shift45 (V : Theory10.Window) (l t : ℝ≥0)
    (c u : ℝ≥0 → Ω → ℝ → ℝ) (φ : ℝ → ℝ) :
    Shift.shiftH (fun _ => l) (segment45 l (l+t) c u (V.test Wiener (l+t) φ)) =
      integrand45 t (later l c) (later l u) (V.test Wiener t φ) := by
  funext s ω y
  simp only [Shift.shiftH,segment45,integrand45,later,mem_Ioc,
    shift_test V l s t y φ]
  simp

variable [F.IsComplete P] [F.IsRightContinuous]

theorem white_rect45 (W : WhiteNoise P F) (l : ℝ≥0) :
    Shift.RectShift (τ := fun _ => l) (isStoppingTime_const F l) W (Shift.white W l) := by
  intro E s t hst
  change ∀ᵐ ω ∂P, W.value (Shift.box l (E.rectangle s t)) ω = _
  rw [Shift.box_rectangle]
  exact Shift.cell_rect W E (l+s) (l+t) (add_le_add_right hst _)

theorem white_relative45 (hj : WhiteRead45 W H J)
    (hi : WhiteRead45 (Shift.white W l) (Shift.shiftH (fun _ => l) H) I) :
    ∀ᵐ ω ∂P, ∀ s, I s ω = J (l+s) ω - J l ω := by
  obtain ⟨p,b,rfl⟩ := hj
  obtain ⟨_,_,rfl⟩ := hi
  filter_upwards [(white_rect45 W l).localIntegral_shift p b] with ω hw
  intro s
  rw [← mul_sub]
  exact congrArg (Real.sqrt 2 * ·) (hw s)

theorem white_segment45 {f : ℝ≥0 × ℝ → ℝ}
    (hj : WhiteRead45 W (integrand45 t c u f) J) (l : ℝ≥0) :
    ∃ I, WhiteRead45 W (segment45 l t c u f) I ∧ I l =ᵐ[P] 0 := by
  rw [← cut_after45]
  obtain ⟨p,b,rfl⟩ := hj
  have hl := isStoppingTime_const F l
  refine ⟨_,⟨Gaussian.after_pred (τ := fun _ => l) hl p,
    Gaussian.after_local (fun _ => l) b,rfl⟩,?_⟩
  filter_upwards [Gaussian.local_after (τ := fun _ => l) W hl p b] with ω hw
  simp only [hw l,min_self,sub_self,mul_zero,Pi.zero_apply]

end Unified.DotTakeover.L44
