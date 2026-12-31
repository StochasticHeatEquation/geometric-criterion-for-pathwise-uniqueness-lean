import Unified.Local18.ZeroState
import Unified.Local18.ActualSurvival

/-! The nonzero witnesses are used only to obtain a driver on a
probability space of the same universe as the chosen original kernel.
Neither comparison nor a zero-start deterministic solution is invoked. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open Unified.Shift
open scoped NNReal ENNReal

namespace Unified.Local18
local notation "FM" => FiniteMeasure ℝ
universe v

variable {γ : ℝ} {K : ℝ≥0 → Kernel FM FM}

theorem exists_nonzero_start : ∃ μ : FM, μ ≠ 0 := by
  refine ⟨⟨Measure.dirac (0:ℝ),inferInstance⟩,?_⟩
  intro e
  exact Measure.dirac_ne_zero (congrArg FiniteMeasure.toMeasure e)

theorem canonical_state_zero (h : canonicalData.{v} K γ) :
    ∀ t : ℝ≥0, K t 0 = Measure.dirac 0 := by
  obtain ⟨μ,hm⟩ := exists_nonzero_start
  rcases h with ⟨hg,rfl,pair⟩ | ⟨α,hg,rfl,pair⟩
  · obtain ⟨Ω,m,P,pr,F,ic,ir,W,_⟩ := pair μ μ hm hm
    exact ZeroState.whiteStateZero W hg
  obtain ⟨Ω,m,P,pr,F,ic,ir,D,_⟩ := pair μ μ hm hm
  exact ZeroState.jumpStateZero D hg

theorem driver_state_zero (h : powerDrivers.{v} K γ) :
    ∀ t : ℝ≥0, K t 0 = Measure.dirac 0 := by
  apply canonical_state_zero.{v} (γ := γ)
  rcases h with hw | ⟨α,hg,eq,pair,_⟩
  · exact Or.inl hw
  exact Or.inr ⟨α,hg,eq,pair⟩

theorem absorbing_driver_upper {k B : ℝ} (data : powerDrivers.{v} K γ)
    (me : MeasurableSet unitEvent) (bands : positiveBands (K 1) k γ B) (hb : 0 ≤ B) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ μ, unitProbability (K 1) μ ≤ U * weight μ :=
  canonical_driver_upper data (driver_state_zero data 1) me bands hb

theorem absorbing_driver_hit_estimates {G : ℝ → FM → FM} {k B : ℝ}
    (data : powerDrivers.{v} K γ) (zoom : ZoomInputs K G)
    (access : shapeAccess K G ∨ zoomAccess K G) (bands : positiveBands (K 1) k γ B)
    (hb : 0 ≤ B) :
    ∃ U : ℝ, 0 ≤ U ∧ (∀ μ, unitProbability (K 1) μ ≤ U * weight μ) ∧
      ∀ L : ℝ, 0 < L → ∃ δ : ℝ, 0 < δ ∧ ∀ μ ∈ box L, δ ≤ unitProbability (K 1) μ :=
  canonical_driver_hit_estimates data (driver_state_zero data 1) zoom access bands hb

end Unified.Local18
