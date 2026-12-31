import Unified.Local18.WindowSplit

/-! The source equations now supply the martingale inputs to both
canonical estimates. Only the spatial split remains inside each step. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open Unified.Shift Unified.Shift.Endpoint Unified.HeatStart Unified.Resolve
open scoped NNReal ENNReal BoundedContinuousFunction

namespace Unified.Local18
local notation "FM" => FiniteMeasure ℝ
universe v

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FM} {u : Paths.Field Ω}

def whiteSplits (γ R C : ℝ) : Prop :=
  ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {μ : FM} {X : Paths.Process Ω} {u : Paths.Field Ω},
    Gaussian.Solution W γ μ X u → ∀ a b : ℝ, b-a = 1 →
    ∃ g : HeatGrid, WindowSplit P X u a b R (2-2*γ) (2*γ) C g

def jumpSplits (α : Stable.Index) (γ R C : ℝ) : Prop :=
  ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {N : Stable.MarkedPRM α P F} {μ : FM} {X : Paths.Process Ω} {u : Paths.Field Ω},
    Stable.LocalSolution N γ μ X u → ∀ a b : ℝ, b-a = 1 →
    ∃ g : HeatGrid, WindowSplit P X u a b R (α.val-α.val*γ) (α.val*γ) C g

def powerSplits (K : ℝ≥0 → Kernel FM FM) (γ R C : ℝ) : Prop :=
  (∃ hg : 1/(2:ℝ) ≤ γ ∧ γ < 1, K = whiteKernel.{v} hg ∧ whitePairs.{v} γ ∧
    windowConstants R C 2 γ ∧ whiteSplits.{v} γ R C) ∨
  (∃ (α : Stable.Index) (hg : 1/α.val ≤ γ ∧ γ < 1),
    K = jumpKernel.{v} (b := α) hg ∧ jumpPairs.{v} α γ ∧
    windowConstants R C α.val γ ∧ rootRule.{v} α ∧ jumpSplits.{v} α γ R C)


theorem windows_of_splits {K : ℝ≥0 → Kernel FM FM} {γ R C : ℝ}
    (data : powerSplits.{v} K γ R C) (hc : 0 < C) : powerWindows.{v} K γ R C := by
  rcases data with ⟨hg,rfl,pair,bounds,inputs⟩ | ⟨α,hg,rfl,pair,bounds,tr,inputs⟩
  · refine Or.inl ⟨hg,rfl,pair,bounds,?_⟩
    intro Ω m P pr F ic ir W μ X u h a b hab
    obtain ⟨g,hs⟩ := inputs h a b hab
    exact ⟨g,window_data_of_split (white_evolution (white_start_iff.mp h).2)
      (white_means h) hc hs⟩
  refine Or.inr ⟨α,hg,rfl,pair,bounds,tr,?_⟩
  intro Ω m P pr F ic ir D μ X u h a b hab
  obtain ⟨g,hs⟩ := inputs h a b hab
  exact ⟨g,window_data_of_split (jump_evolution (jump_start_iff.mp h).2)
    (jump_means h (tr D)) hc hs⟩

theorem canonical_split_hit_estimates {K : ℝ≥0 → Kernel FM FM} {G : ℝ → FM → FM}
    {γ k B R C : ℝ} (data : powerSplits.{v} K γ R C) (zero : K 1 0 = Measure.dirac 0)
    (zoom : ZoomInputs K G) (access : shapeAccess K G ∨ zoomAccess K G)
    (bands : positiveBands (K 1) k γ B) (hr : 4 ≤ R) (hc : 0 < C) (hb : 0 ≤ B) :
    ∃ U : ℝ, 0 ≤ U ∧ (∀ μ, unitProbability (K 1) μ ≤ U * weight μ) ∧ boxLower (K 1) :=
  canonical_window_hit_estimates (windows_of_splits data hc) zero zoom access bands hr hc hb

end Unified.Local18
