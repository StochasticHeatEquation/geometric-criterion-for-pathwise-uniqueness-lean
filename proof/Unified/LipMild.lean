import Unified.LipMildDual
import Unified.RenewRepresentation

/-! Hilbert-space mild representations of both general weak equations.
The stochastic convolution uses the nonnegative amplitude and the
representation identifies the original density almost everywhere. -/
open MeasureTheory SheTheorem Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Couple
open Stable Shift Unified.Conv
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {W : WhiteNoise P F} {b : ℝ → ℝ → ℝ} {μ : FiniteMeasure ℝ}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {a : Index} {D : MarkedPRM a P F}

theorem WhiteEquation.conv_clock (h : WhiteEquation W b μ X u)
    (hb : Measurable (Function.uncurry b))
    (hn : ∀ (y : ℝ) (r : ℝ≥0), 0 ≤ b y r) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, Tail.clock 2 0 T (integrand T 1 (amp b u)) ω ≠ ∞ := by
  filter_upwards [h.global_clock hb hn] with ω hw
  exact integrand_clock (amp_pred hb h.paths.predictable) (by norm_num) (hw T).ne

omit [F.IsRightContinuous] in
theorem JumpEquation.conv_clock (h : JumpEquation D b μ X u)
    (hb : Measurable (Function.uncurry b))
    (hn : ∀ (y : ℝ) (r : ℝ≥0), 0 ≤ b y r) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, Tail.clock a.val 0 T (integrand T 1 (amp b u)) ω ≠ ∞ := by
  filter_upwards [h.global_clock hb hn] with ω hw
  exact integrand_clock (amp_pred hb h.paths.predictable) (zero_lt_one.trans a.property.1) (hw T).ne

theorem WhiteEquation.mild (h : WhiteEquation W b μ X u)
    (hb : Measurable (Function.uncurry b))
    (hn : ∀ (y : ℝ) (r : ℝ≥0), 0 ≤ b y r) (T : ℝ≥0) :
    ∃ M, Tail.Walsh W basis (integrand_pred (amp_pred hb h.paths.predictable) T 1) (h.conv_clock hb hn T) M ∧
      ∀ᵐ ω ∂P, Represents T μ u M ω := by
  obtain ⟨M,j⟩ := Tail.walsh_exists basis W (integrand_pred (amp_pred hb h.paths.predictable) T 1) (h.conv_clock hb hn T)
  refine ⟨M,j,random_represents (path_random h.paths) fun G => ?_⟩
  have hj := j.scalarize (test G)
  rw [integrand_pair] at hj
  obtain ⟨hp,hl,he⟩ := hj
  obtain ⟨_,_,hd⟩ := h.duality hb hn T G
  filter_upwards [he,hd] with ω hw hw'
  rw [inner_add_right,init_pair,hw T]
  exact hw'.2

theorem JumpEquation.mild (h : JumpEquation D b μ X u)
    (hb : Measurable (Function.uncurry b))
    (hn : ∀ (y : ℝ) (r : ℝ≥0), 0 ≤ b y r) (T : ℝ≥0) :
    ∃ M, Tail.Jump basis D (integrand T 1 (amp b u)) 0 T univ M ∧
      ∀ᵐ ω ∂P, Represents T μ u M ω := by
  obtain ⟨M,j⟩ := Tail.jump_exists basis D (integrand_pred (amp_pred hb h.paths.predictable) T 1)
    MeasurableSet.univ (h.conv_clock hb hn T)
  refine ⟨M,j,random_represents (path_random h.paths) fun G => ?_⟩
  obtain ⟨I,hi,he⟩ := h.duality hb hn T G
  have hj := j.scalarize (integrand_pred (amp_pred hb h.paths.predictable) T 1) MeasurableSet.univ
    (h.conv_clock hb hn T) (test G)
  rw [jump_field] at hj
  filter_upwards [he,hi.unique hj] with ω hw hω
  rw [hw.2,hω T,inner_add_right,init_pair]
  rfl

end Unified.Couple
