import Unified.Local18.ThermalSteps
import Unified.Local18.ShapeLower

/-! Joint upper and box-lower estimates for the canonical kernels.
The heat-step inputs are on genuine solutions, with j = αγ and
d = α - j. Neither an interval survival probability estimate nor a
boundary-hitting probability estimate is supplied as input. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set SheTheorem Unified.Shift
open scoped NNReal ENNReal

namespace Unified.Local18
local notation "FM" => FiniteMeasure ℝ
universe v

def whiteSteps (γ R C : ℝ) : Prop :=
  ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {μ : FM} {X : Paths.Process Ω} {u : Paths.Field Ω},
    Gaussian.Solution W γ μ X u → ∀ a b : ℝ, b-a = 1 →
    Nonempty (ThermalSteps P X a b R (2-2*γ) (2*γ) C)

def jumpSteps (α : Stable.Index) (γ R C : ℝ) : Prop :=
  ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {N : Stable.MarkedPRM α P F} {μ : FM} {X : Paths.Process Ω} {u : Paths.Field Ω},
    Stable.LocalSolution N γ μ X u → ∀ a b : ℝ, b-a = 1 →
    Nonempty (ThermalSteps P X a b R (α.val-α.val*γ) (α.val*γ) C)

def powerSteps (K : ℝ≥0 → Kernel FM FM) (γ R C : ℝ) : Prop :=
  (∃ hg : 1/(2:ℝ) ≤ γ ∧ γ < 1, K = whiteKernel.{v} hg ∧ whitePairs.{v} γ ∧
    whiteSteps.{v} γ R C) ∨
  (∃ (α : Stable.Index) (hg : 1/α.val ≤ γ ∧ γ < 1),
    K = jumpKernel.{v} (b := α) hg ∧ jumpPairs.{v} α γ ∧ jumpSteps.{v} α γ R C)

theorem thermal_bound {Q : Kernel FM FM} {R d j C : ℝ}
    (hd : 0 < d) (hj : 1 ≤ j) (hc : 0 < C) (data : thermalData.{v} Q R d j C) :
    ∃ A : ℝ, 0 ≤ A ∧ positiveSurvival Q A R :=
  ⟨_, (crossingCost_pos (inv_pos.mpr (barrier_pos hc d j)) (contraction_rate d)).le,
    survival_from_thermal hd hj hc data⟩

theorem canonical_thermal_data {K : ℝ≥0 → Kernel FM FM} {γ R C : ℝ}
    (steps : powerSteps.{v} K γ R C) (hc : 0 < C) :
    canonicalData.{v} K γ ∧ ∃ A : ℝ, 0 ≤ A ∧ positiveSurvival (K 1) A R := by
  rcases steps with ⟨hg,rfl,pair,thermal⟩ | ⟨α,hg,rfl,pair,thermal⟩
  · refine ⟨Or.inl ⟨hg,rfl,pair⟩, thermal_bound.{v}
      (by linarith [hg.2] : 0 < 2-2*γ) (by linarith [hg.1] : 1 ≤ 2*γ) hc ?_⟩
    intro μ hm a b hab
    obtain ⟨Ω,m,P,pr,F,ic,ir,W,X,u,h,law⟩ := (white_data hg pair).1 μ hm
    exact ⟨Ω,m,P,pr,X,h.paths.initial,(h.paths.adapted 1).mono (F.le _) le_rfl,law,
      thermal h a b hab⟩
  have pos := zero_lt_one.trans α.property.1
  have hj : 1 ≤ α.val*γ := by rw [mul_comm]; exact (div_le_iff₀ pos).mp hg.1
  have hd : 0 < α.val-α.val*γ := sub_pos.mpr (mul_lt_of_lt_one_right pos hg.2)
  refine ⟨Or.inr ⟨α,hg,rfl,pair⟩, thermal_bound.{v} hd hj hc ?_⟩
  intro μ hm a b hab
  obtain ⟨Ω,m,P,pr,F,ic,ir,N,X,u,h,law⟩ := (jump_data hg pair).1 μ hm
  exact ⟨Ω,m,P,pr,X,h.paths.initial,(h.paths.adapted 1).mono (F.le _) le_rfl,law,
    thermal h a b hab⟩

theorem canonical_thermal_upper {K : ℝ≥0 → Kernel FM FM} {γ k B R C : ℝ}
    (steps : powerSteps.{v} K γ R C) (zero : K 1 0 = Measure.dirac 0)
    (me : MeasurableSet unitEvent) (bands : positiveBands (K 1) k γ B)
    (hr : 0 < R) (hc : 0 < C) (hb : 0 ≤ B) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ μ, unitProbability (K 1) μ ≤ U * weight μ := by
  obtain ⟨sol,A,ha,surv⟩ := canonical_thermal_data steps hc
  exact canonical_bands_upper K sol zero me bands surv ha hr hb

theorem canonical_thermal_hit_estimates {K : ℝ≥0 → Kernel FM FM} {F : ℝ → FM → FM}
    {γ k B R C : ℝ} (steps : powerSteps.{v} K γ R C) (zero : K 1 0 = Measure.dirac 0)
    (zoom : ZoomInputs K F) (access : shapeAccess K F ∨ zoomAccess K F)
    (bands : positiveBands (K 1) k γ B) (hr : 0 < R) (hc : 0 < C) (hb : 0 ≤ B) :
    ∃ U : ℝ, 0 ≤ U ∧ (∀ μ, unitProbability (K 1) μ ≤ U * weight μ) ∧ boxLower (K 1) := by
  obtain ⟨sol,A,ha,surv⟩ := canonical_thermal_data steps hc
  have mark := (canonical_facts sol).1
  have h := access.elim (reach_from_shapes zoom) (reach_from_zoom zoom)
  exact canonical_hit_estimates sol zero zoom h bands surv ha hr hb

end Unified.Local18
