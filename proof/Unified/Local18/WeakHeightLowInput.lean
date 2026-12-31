import Unified.Local18.WeakHeightLowWindow
import Unified.Local17.WeakHeat

/-! Original lowInput, with both actual Gaussian and stable
instances and the exact same residual-clock decay interface. -/
open Filter Set MeasureTheory ProbabilityTheory Unified SheTheorem CriticalGeometry
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local18
open Unified.Local17.Physical
local notation "FM" => FiniteMeasure ℝ
universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {α γ C : ℝ} {μ : FM}
    {X Y : Paths.Process Ω} {u v : Paths.Field Ω} {K : Law}

theorem weak_height_low_input (actual : actualLaw.{v} K α γ)
    (ha : 1 < α) (hg : 0 ≤ γ) (hg' : γ < 1) (hc : 0 ≤ C)
    (bands : ∀ ν : FM, ν ≠ 0 → bandAt (K 1 ν) ν (powerIndex α γ) 0 γ C)
    (path : Paths.PathData P F α μ X u) (tr : ∀ t, Shift.Transition P F X t (K t)) :
    ∀ b : ℝ, 0 < b → lowInput P F X u α γ b (powerIndex α γ) := by
  intro b hb
  have hH : 0 ≤ b^(-1/(1-γ)) := Real.rpow_nonneg hb.le _
  obtain ⟨A,pA,bd⟩ := actual_height_window actual ha hg hg' hc hH bands
  refine ⟨A,pA,?_⟩
  intro n
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with l hl
  exact ae_of_all _ fun x => bd path tr (scale n) l x (scalePos n) hl

theorem weak_height_low_decay (actual : actualLaw.{v} K α γ)
    (ha : 1 < α) (ha' : α ≤ 2) (hg : 1/α ≤ γ) (hg' : γ < 1) (hc : 0 ≤ C)
    (bands : ∀ ν : FM, ν ≠ 0 → bandAt (K 1 ν) ν (powerIndex α γ) 0 γ C)
    (px : Paths.PathData P F α μ X u) (py : Paths.PathData P F α μ Y v)
    (tx : ∀ t, Shift.Transition P F X t (K t)) (ty : ∀ t, Shift.Transition P F Y t (K t))
    {b : ℝ} (hb : 0 < b) :
    decayInput P F u v α γ b (powerIndex α γ) X ∧
      decayInput P F u v α γ b (powerIndex α γ) Y := by
  have g : 0 ≤ γ := (one_div_nonneg.mpr (by linarith : 0 ≤ α)).trans hg
  have x := weak_height_low_input actual ha g hg' hc bands px tx b hb
  have y := weak_height_low_input actual ha g hg' hc bands py ty b hb
  exact ⟨lowToDecay px px.predictable py.predictable ha ha' hg hg' hb x (Or.inl rfl),
    lowToDecay py px.predictable py.predictable ha ha' hg hg' hb y (Or.inr rfl)⟩

variable [F.IsRightContinuous] [F.IsComplete P]

theorem white_weak_height_low_input {W : WhiteNoise P F}
    (sol : Gaussian.WeakSolution W γ μ X u) (hm : μ ≠ 0) (hc : 0 ≤ C)
    (bands : ∀ ν : FM, ν ≠ 0 →
      bandAt (Shift.whiteKernel.{v} sol.admissible 1 ν) ν (powerIndex 2 γ) 0 γ C) :
    ∀ b : ℝ, 0 < b → lowInput P F X u 2 γ b (powerIndex 2 γ) := by
  have hX := white_weak_heat hm sol
  exact weak_height_low_input (white_actual_law.{v} sol.admissible)
    (by norm_num) (by linarith [sol.admissible.1]) sol.admissible.2 hc bands hX.1 hX.2.2.1

theorem jump_weak_height_low_input {a : Stable.Index} {D : Stable.MarkedPRM a P F}
    (sol : Stable.LocalWeakSolution D γ μ X u) (hm : μ ≠ 0) (hc : 0 ≤ C)
    (bands : ∀ ν : FM, ν ≠ 0 →
      bandAt (Shift.jumpKernel.{v} (b:=a) sol.admissible 1 ν) ν (powerIndex a.val γ) 0 γ C) :
    ∀ b : ℝ, 0 < b → lowInput P F X u a.val γ b (powerIndex a.val γ) := by
  have hX := jump_weak_heat hm sol
  exact weak_height_low_input (jump_actual_law.{v} (a:=a) sol.admissible)
    a.property.1 ((one_div_nonneg.mpr (zero_le_one.trans a.property.1.le)).trans sol.admissible.1)
    sol.admissible.2 hc bands hX.1 hX.2.2.1

end Unified.Local18
#print axioms Unified.Local18.weak_height_low_input
#print axioms Unified.Local18.weak_height_low_decay
#print axioms Unified.Local18.white_weak_height_low_input
#print axioms Unified.Local18.jump_weak_height_low_input
#check @Unified.Local18.weak_height_low_input
