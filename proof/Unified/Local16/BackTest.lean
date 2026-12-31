import Unified.Local16.TrueMass
import Unified.LipMildOperator
import Unified.MildRestart
import Unified.MildSpaceTime

/-! A bounded deterministic backward heat test inherits the true martingale
property. Restricting the heat test agrees with stopping the same integral. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
  Unified.Stable Unified.Couple Unified.Mild Unified.Gaussian
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u : Paths.Field Ω} {X : Paths.Process Ω} {μ : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ : ℝ} {s T : ℝ≥0} {f : ℝ →ᵇ ℝ}

omit [IsProbabilityMeasure P] in
theorem weighted_root {H : Ω → ℝ≥0 → ℝ → ℝ} {B : ℝ} {g : ℝ≥0 × ℝ → ℝ}
    (hc : ∀ t, (∫⁻ ω, amplitudeClock a H 0 t ω ^ (1/a.val) ∂P) < ∞)
    (hg : ∀ z, ‖g z‖ ≤ B) (t : ℝ≥0) :
    (∫⁻ ω, amplitudeClock a (fun w r y => g (r,y) * H w r y) 0 t ω ^ (1/a.val) ∂P) < ∞ := by
  have ha := zero_lt_one.trans a.property.1
  let C := ENNReal.ofReal B ^ a.val
  have hC : C ≠ ∞ := (ENNReal.rpow_lt_top_of_nonneg ha.le ENNReal.ofReal_ne_top).ne
  have hk : C ^ (1/a.val) ≠ ∞ := (ENNReal.rpow_lt_top_of_nonneg (one_div_pos.mpr ha).le hC).ne
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top hk.lt_top (hc t))
  rw [← lintegral_const_mul' _ _ hk]
  apply lintegral_mono
  intro ω
  dsimp only
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr ha).le,amplitudeClock,amplitudeClock,
    ← lintegral_const_mul' _ _ hC]
  apply ENNReal.rpow_le_rpow _ (one_div_pos.mpr ha).le
  apply lintegral_mono
  intro r
  dsimp only
  rw [← lintegral_const_mul' _ _ hC]
  apply lintegral_mono
  intro y
  dsimp only
  rw [eNorm_mul,ENNReal.mul_rpow_of_nonneg _ _ ha.le]
  apply mul_le_mul_left
  apply ENNReal.rpow_le_rpow _ ha.le
  rw [Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (by simpa only [Real.norm_eq_abs] using hg (r,y))

variable [F.IsComplete P] [F.IsRightContinuous]

theorem backward_restrict {I J : ℝ≥0 → Ω → ℝ} (hst : s ≤ T)
    (hi : Compensated D (timeMarkField 1 u (backward T T f)) I)
    (hj : Compensated D (timeMarkField 1 u (backward s T f)) J) :
    J T =ᵐ[P] I s := by
  let g := timeMarkField 1 u (backward T T f)
  have h := hi.sub (hi.after_stop (τ := fun _ => s) (isStoppingTime_const F s))
  have he : g - (later (fun _ => s)).indicator g = timeMarkField 1 u (backward s T f) := by
    funext z
    by_cases hz : s < z.2.1
    · simp [later,hz,g,timeMarkField,backward,onTime,not_le.mpr hz]
    · have hs := le_of_not_gt hz
      simp [later,hz,g,timeMarkField,backward,onTime,Set.indicator,hs,hs.trans hst]
  unfold g at he
  rw [he] at h
  filter_upwards [hj.unique h] with ω hw
  simpa only [Pi.sub_apply,min_eq_left hst,sub_sub_cancel] using hw T

end Unified.Local16
