import Unified.DotTakeover.IndicatorShortActual
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Real SheTheorem Unified Unified.Local16
open scoped NNReal ENNReal Topology
namespace Unified.DotTakeover.IndicatorShort
open Unified.Laplace30

/-- Fixed common compact support and supremum bound can be restricted to
smaller original test supports, keeping C and epsilon unchanged. -/
theorem uniform_continuous_short_mono {Q : Terminal} {S T : Set ℝ} {A B v a C e : ℝ}
    (hST : S⊆T) (hAB : A≤B) (h : UniformContinuousShort Q T B v a C e) :
    UniformContinuousShort Q S A v a C e := by
  intro f hf hc hs ht
  exact h f hf hc (hs.trans hST) ⟨ht.measurable,ht.nonneg,fun y => (ht.bound y).trans hAB⟩

theorem center_closedBall_common {x r : ℝ} (hx : |x|≤2) :
    Metric.closedBall x r ⊆ Metric.closedBall (0:ℝ) (2+r) := by
  intro y hy
  change dist y 0 ≤ 2+r
  have h₁ : dist y x ≤ r := hy
  have h₂ : dist x 0≤2 := by simpa [Real.dist_eq] using hx
  exact (dist_triangle y x 0).trans (by linarith)

theorem first_radius_le_second {R u : ℝ} (hR : 0≤R) :
    R*Real.sqrt u/4 ≤ 3/4*R*Real.sqrt u := by
  have h := mul_nonneg hR (Real.sqrt_nonneg u)
  nlinarith only [h]

theorem first_amplitude_le_second {u b : ℝ} (hu : 0<u) (hu1 : u≤1) (hb : 0≤b) :
    (u^b)⁻¹ ≤ ((u^b)^2)⁻¹ := by
  have hp : 0<u^b := Real.rpow_pos_of_pos hu _
  have h1 : u^b≤1 := Real.rpow_le_one hu.le hu1 hb
  have hsq : (u^b)^2≤u^b := by nlinarith [mul_nonneg hp.le (sub_nonneg.mpr h1)]
  exact (inv_le_inv₀ hp (sq_pos_of_pos hp)).mpr hsq

/-- At a fixed physical u, a single common compact support and amplitude
dominate both exact original occupation and hit-oscillation tests,
uniformly over all original centers. -/
theorem both_uniform_tests_of_common {Q : Terminal} {u b R v a C e x : ℝ}
    (hu : 0<u) (hu1 : u≤1) (hb : 0≤b) (hR : 0≤R) (hx : |x|≤2)
    (h : UniformContinuousShort Q (Metric.closedBall (0:ℝ) (2+3/4*R*Real.sqrt u))
      (((u^b)^2)⁻¹) v a C e) :
    UniformContinuousShort Q (Metric.closedBall x (R*Real.sqrt u/4)) ((u^b)⁻¹) v a C e ∧
      UniformContinuousShort Q (Metric.closedBall x (3/4*R*Real.sqrt u)) (((u^b)^2)⁻¹) v a C e := by
  have hBall : Metric.closedBall x (3/4*R*Real.sqrt u) ⊆
      Metric.closedBall (0:ℝ) (2+3/4*R*Real.sqrt u) := by
    simpa only [add_assoc] using center_closedBall_common (r:=3/4*R*Real.sqrt u) hx
  exact ⟨uniform_continuous_short_mono (Set.Subset.trans
      (Metric.closedBall_subset_closedBall (first_radius_le_second hR)) hBall)
      (first_amplitude_le_second hu hu1 hb) h,
    uniform_continuous_short_mono hBall le_rfl h⟩

end Unified.DotTakeover.IndicatorShort
#print axioms Unified.DotTakeover.IndicatorShort.uniform_continuous_short_mono
#print axioms Unified.DotTakeover.IndicatorShort.center_closedBall_common
#print axioms Unified.DotTakeover.IndicatorShort.both_uniform_tests_of_common

