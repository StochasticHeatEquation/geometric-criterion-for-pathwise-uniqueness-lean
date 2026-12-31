import Unified.Local18.DenseSplit
import Unified.Local18.SplitHit

/-! Neither driver needs a supplied grid, local test, slice cost,
or spatial split. Choose a common radius and price for all starts. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open Unified.Shift Unified.Shift.Endpoint Unified.HeatStart Unified.Resolve
open scoped NNReal ENNReal BoundedContinuousFunction

namespace Unified.Local18
local notation "FM" => FiniteMeasure ℝ
universe v

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FM} {u : Paths.Field Ω}

def powerDrivers (K : ℝ≥0 → Kernel FM FM) (γ : ℝ) : Prop :=
  (∃ hg : 1/(2:ℝ) ≤ γ ∧ γ < 1, K = whiteKernel.{v} hg ∧ whitePairs.{v} γ) ∨
  (∃ (α : Stable.Index) (hg : 1/α.val ≤ γ ∧ γ < 1),
    K = jumpKernel.{v} (b := α) hg ∧ jumpPairs.{v} α γ ∧
    rootRule.{v} α)


theorem choose_constants (α γ : ℝ) : ∃ R C, 4 ≤ R ∧ 0 < C ∧ windowConstants R C α γ := by
  obtain ⟨R,hr,hw⟩ := far_radius (α-α*γ)
  exact ⟨R,max 1 (clockFactor (α-α*γ) * nearPrice R α (α*γ)),hr,
    zero_lt_one.trans_le (le_max_left ..),hw,le_max_right ..⟩

theorem white_splits {γ R C : ℝ} (hg : 1/(2:ℝ) ≤ γ ∧ γ < 1) (hr : 4 ≤ R) (hc : 0 < C) :
    whiteSplits.{v} γ R C := by
  intro Ω m P pr F ic ir W μ X u h a b hab
  exact ⟨denseHeatGrid,dense_split (white_means h) h.paths hr hab (by linarith [hg.2])
    (by linarith [hg.1]) hc
    (window_probes (white_evolution (white_start_iff.mp h).2) a b R hc denseHeatGrid)⟩

theorem jump_splits {α : Stable.Index} {γ R C : ℝ} (hg : 1/α.val ≤ γ ∧ γ < 1)
    (tr : rootRule.{v} α) (hr : 4 ≤ R) (hc : 0 < C) : jumpSplits.{v} α γ R C := by
  intro Ω m P pr F ic ir D μ X u h a b hab
  have pos := zero_lt_one.trans α.property.1
  have hj : 1 ≤ α.val*γ := by rw [mul_comm]; exact (div_le_iff₀ pos).mp hg.1
  exact ⟨denseHeatGrid,dense_split (jump_means h (tr D)) h.paths hr hab
    (sub_pos.mpr (mul_lt_of_lt_one_right pos hg.2)) hj hc
    (window_probes (jump_evolution (jump_start_iff.mp h).2) a b R hc denseHeatGrid)⟩

theorem windows_of_drivers {K : ℝ≥0 → Kernel FM FM} {γ : ℝ}
    (data : powerDrivers.{v} K γ) : ∃ R C, 4 ≤ R ∧ 0 < C ∧ powerWindows.{v} K γ R C := by
  rcases data with ⟨hg,rfl,pair⟩ | ⟨α,hg,rfl,pair,tr⟩
  · obtain ⟨R,C,hr,hc,bounds⟩ := choose_constants 2 γ
    exact ⟨R,C,hr,hc,windows_of_splits
      (Or.inl ⟨hg,rfl,pair,bounds,white_splits hg hr hc⟩) hc⟩
  obtain ⟨R,C,hr,hc,bounds⟩ := choose_constants α.val γ
  exact ⟨R,C,hr,hc,windows_of_splits
    (Or.inr ⟨α,hg,rfl,pair,bounds,tr,jump_splits hg tr hr hc⟩) hc⟩

theorem canonical_driver_hit_estimates {K : ℝ≥0 → Kernel FM FM} {G : ℝ → FM → FM}
    {γ k B : ℝ} (data : powerDrivers.{v} K γ) (zero : K 1 0 = Measure.dirac 0)
    (zoom : ZoomInputs K G) (access : shapeAccess K G ∨ zoomAccess K G)
    (bands : positiveBands (K 1) k γ B) (hb : 0 ≤ B) :
    ∃ U : ℝ, 0 ≤ U ∧ (∀ μ, unitProbability (K 1) μ ≤ U * weight μ) ∧ boxLower (K 1) := by
  obtain ⟨R,C,hr,hc,win⟩ := windows_of_drivers data
  exact canonical_window_hit_estimates win zero zoom access bands hr hc hb

end Unified.Local18
