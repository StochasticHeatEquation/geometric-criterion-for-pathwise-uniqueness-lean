import Unified.DotTakeover.G04Laplace.G04GaussTailR4
import Unified.DotTakeover.G04Laplace.G04HeatWindowR2
open MeasureTheory Set Filter SheTheorem Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional SHEClosed.Weighted
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 1000000
namespace SHEClosed.Actual
open Unified.Stable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {u : Paths.Field Ω} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    {W : WhiteNoise P F} {α : Stable.Index} {D : Stable.MarkedPRM α P F} {γ : ℝ} {r : ℝ≥0}

theorem interior_moment_restrict {r T L : ℝ} (hTL : T ≤ L) (j : ℝ)
    {M : ℝ≥0∞}
    (hm : ∀ᵐ p ∂(volume.restrict (Icc r L)).prod volume,
      (∫⁻ ξ, (u p.1.toNNReal ξ p.2:ℝ≥0∞)^j ∂P) ≤ M) :
    ∀ᵐ p ∂(volume.restrict (Ioc r T)).prod volume,
      (∫⁻ ξ, (u p.1.toNNReal ξ p.2:ℝ≥0∞)^j ∂P) ≤ M := by
  have hsub : Ioc r T ⊆ Icc r L := fun _ hz => ⟨hz.1.le,hz.2.trans hTL⟩
  exact ae_mono (Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl) hm

/-- With r>0 fixed, the actual stable terminal discrepancy is uniformly
small in space as T decreases to r. Its coefficient does not depend on T. -/
theorem stable_shifted_pointwise (h : Stable.LocalWeakSolution D γ μ X u) (hr : 0 < r) :
    ∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ (T : ℝ≥0) (hrT : r < T), T ≤ r+1 → ∀ x,
      (∫⁻ ω, ‖(profile X (bot_le.trans_lt hrT) x ω:ℝ)-back X T x r ω‖ₑ ∂P) ≤
        ENNReal.ofReal (Tail.stableConst (finiteConstant α).toReal α.val 1) *
          (ENNReal.ofReal (bracket α.val * ((T:ℝ)-r)^((3-α.val)/2)) * M)^(1/α.val:ℝ) := by
  have ha0 := zero_lt_one.trans α.property.1
  have hj : 1 ≤ α.val*γ := (div_le_iff₀' ha0).mp h.admissible.1
  have hj' : α.val*γ < α.val := by simpa using mul_lt_mul_of_pos_left h.admissible.2 ha0
  have hg0 := (div_nonneg zero_le_one ha0.le).trans h.admissible.1
  obtain ⟨K,hK,hm⟩ := stable_predictable_window_mass h
    (show 0 < (r:ℝ)+1 by positivity) hj hj'
  let M := ENNReal.ofReal (K*(1+(r:ℝ)^(-(α.val*γ)/2)*(μ.toMeasure.real univ)^(α.val*γ)))
  refine ⟨M,ENNReal.ofReal_ne_top,?_⟩
  intro T hrT hT x
  have hmr := interior_moment_restrict (T:=(T:ℝ)) (r:=(r:ℝ))
    (show (T:ℝ) ≤ (r:ℝ)+1 by exact_mod_cast hT) (α.val*γ) (hm r (NNReal.coe_pos.mpr hr))
  have hc := terminal_tail_clock_bound h.paths.predictable ha0 α.property.2.le hg0 hrT M hmr x
  have hf := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by exact ENNReal.ofReal_ne_top)) hc
  apply (stable_terminal_tail_l1 h hrT x hf).trans
  exact mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow hc (by positivity)) bot_le

/-- The same positive-time small-window bound holds for actual Gaussian
forward dynamics, including gamma=1/2. -/
theorem gaussian_shifted_pointwise (h : Gaussian.WeakSolution W γ μ X u) (hr : 0 < r) :
    ∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ (T : ℝ≥0) (hrT : r < T), T ≤ r+1 → ∀ x,
      (∫⁻ ω, ‖(profile X (bot_le.trans_lt hrT) x ω:ℝ)-back X T x r ω‖ₑ ∂P) ≤
        whiteC 1 * (ENNReal.ofReal (bracket 2 * ((T:ℝ)-r)^(((3:ℝ)-2)/2)) * M)^(1/2:ℝ) := by
  have hg : 0 ≤ γ := (by norm_num : (0:ℝ) ≤ 1/2).trans h.admissible.1
  have hj : 1 ≤ 2*γ := by linarith [h.admissible.1]
  obtain ⟨K,hK,hm⟩ := gaussian_predictable_window_mass h
    (show 0 < (r:ℝ)+1 by positivity) hj
  let M := ENNReal.ofReal (K*(1+(r:ℝ)^(-(2*γ)/2)*(μ.toMeasure.real univ)^(2*γ)))
  refine ⟨M,ENNReal.ofReal_ne_top,?_⟩
  intro T hrT hT x
  have hmr := interior_moment_restrict (T:=(T:ℝ)) (r:=(r:ℝ))
    (show (T:ℝ) ≤ (r:ℝ)+1 by exact_mod_cast hT) (2*γ) (hm r (NNReal.coe_pos.mpr hr))
  have hc := terminal_tail_clock_bound h.paths.predictable (by norm_num : 0 < (2:ℝ)) le_rfl hg hrT M hmr x
  have hf := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by exact ENNReal.ofReal_ne_top)) hc
  apply (gaussian_terminal_tail_l1 h hrT x hf).trans
  exact mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow hc (by norm_num)) bot_le

end SHEClosed.Actual
#print axioms SHEClosed.Actual.interior_moment_restrict
#print axioms SHEClosed.Actual.stable_shifted_pointwise
#print axioms SHEClosed.Actual.gaussian_shifted_pointwise
