import Unified.Local18.NearIntegral

/-! Fixed time one, unchanged unit interval and box quantifiers. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open Unified.Shift Unified.Shift.Endpoint Unified.HeatStart
open scoped NNReal ENNReal

namespace Unified.Local18
local notation "FM" => FiniteMeasure ℝ
universe v

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FM}

def whiteWindows (γ R C : ℝ) : Prop :=
  ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {μ : FM} {X : Paths.Process Ω} {u : Paths.Field Ω},
    Gaussian.Solution W γ μ X u → ∀ a b : ℝ, b-a = 1 →
    ∃ g : HeatGrid, WindowData P X u a b R (2-2*γ) (2*γ) C g

def jumpWindows (α : Stable.Index) (γ R C : ℝ) : Prop :=
  ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {N : Stable.MarkedPRM α P F} {μ : FM} {X : Paths.Process Ω} {u : Paths.Field Ω},
    Stable.LocalSolution N γ μ X u → ∀ a b : ℝ, b-a = 1 →
    ∃ g : HeatGrid, WindowData P X u a b R (α.val-α.val*γ) (α.val*γ) C g

def windowConstants (R C α γ : ℝ) : Prop :=
  Real.exp (-(R^2)/32) ≤ smallFee (α-α*γ) ∧
  clockFactor (α-α*γ) * nearPrice R α (α*γ) ≤ C

def powerWindows (K : ℝ≥0 → Kernel FM FM) (γ R C : ℝ) : Prop :=
  (∃ hg : 1/(2:ℝ) ≤ γ ∧ γ < 1, K = whiteKernel.{v} hg ∧ whitePairs.{v} γ ∧
    windowConstants R C 2 γ ∧ whiteWindows.{v} γ R C) ∨
  (∃ (α : Stable.Index) (hg : 1/α.val ≤ γ ∧ γ < 1),
    K = jumpKernel.{v} (b := α) hg ∧ jumpPairs.{v} α γ ∧
    windowConstants R C α.val γ ∧ rootRule.{v} α ∧ jumpWindows.{v} α γ R C)

theorem steps_of_windows {K : ℝ≥0 → Kernel FM FM} {γ R C : ℝ}
    (data : powerWindows.{v} K γ R C) (hr : 4 ≤ R) (hc : 0 < C) :
    powerSteps.{v} K γ R C := by
  rcases data with ⟨hg,rfl,pair,⟨wide,price⟩,inputs⟩ |
    ⟨α,hg,rfl,pair,⟨wide,price⟩,tr,inputs⟩
  · refine Or.inl ⟨hg,rfl,pair,?_⟩
    intro Ω m P pr F ic ir W μ X u h a b hab
    obtain ⟨g,d⟩ := inputs h a b hab
    exact window_steps (white_means h) h.paths hr hab (by linarith [hg.2])
      (by linarith [hg.1]) hc wide (by rw [sub_add_cancel]; exact price) d
  refine Or.inr ⟨α,hg,rfl,pair,?_⟩
  intro Ω m P pr F ic ir D μ X u h a b hab
  obtain ⟨g,d⟩ := inputs h a b hab
  have pos := zero_lt_one.trans α.property.1
  have hj : 1 ≤ α.val*γ := by rw [mul_comm]; exact (div_le_iff₀ pos).mp hg.1
  exact window_steps (jump_means h (tr D)) h.paths hr hab
    (sub_pos.mpr (mul_lt_of_lt_one_right pos hg.2)) hj hc wide
    (by rw [sub_add_cancel]; exact price) d

theorem canonical_window_hit_estimates {K : ℝ≥0 → Kernel FM FM} {G : ℝ → FM → FM}
    {γ k B R C : ℝ} (data : powerWindows.{v} K γ R C) (zero : K 1 0 = Measure.dirac 0)
    (zoom : ZoomInputs K G) (access : shapeAccess K G ∨ zoomAccess K G)
    (bands : positiveBands (K 1) k γ B) (hr : 4 ≤ R) (hc : 0 < C) (hb : 0 ≤ B) :
    ∃ U : ℝ, 0 ≤ U ∧ (∀ μ, unitProbability (K 1) μ ≤ U * weight μ) ∧ boxLower (K 1) :=
  canonical_thermal_hit_estimates (steps_of_windows data hr hc) zero zoom access bands
    (by linarith) hc hb

end Unified.Local18
