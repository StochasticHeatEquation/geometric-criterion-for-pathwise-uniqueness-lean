import Unified.DotTakeover.G04Laplace.G04SmoothL1R3
import Mathlib.MeasureTheory.Integral.PeakFunction
import Mathlib.Analysis.Convex.Integral
open MeasureTheory Set Filter Unified SheTheorem Metric Bornology
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
set_option maxHeartbeats 900000
namespace G04.Dual.Smooth

/-- Gaussian unit-variance peak has decay faster than the real dimension,
as required by the genuine Haar-measure peak-function theorem. -/
theorem unit_heat_decay :
    Tendsto (fun x : ℝ => ‖x‖ ^ Module.finrank ℝ ℝ * heatKernel 1 x)
      (cobounded ℝ) (𝓝 0) := by
  let C : ℝ := (Real.sqrt (2*Real.pi))⁻¹
  have hC : 0 ≤ C := by unfold C; positivity
  have hl : Tendsto (fun x : ℝ => C * (‖x‖*Real.exp (-‖x‖))) (cobounded ℝ) (𝓝 0) := by
    have hu := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_norm_cobounded_atTop (E:=ℝ))).const_mul C
    simpa only [Function.comp_apply,pow_one,mul_zero] using hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
  · exact Eventually.of_forall fun x => mul_nonneg (by positivity) (heatKernel_nonneg _ _)
  · filter_upwards [tendsto_norm_cobounded_atTop (E:=ℝ) (Ici_mem_atTop 2)] with x hx
    simp only [Module.finrank_self,pow_one]
    change (2:ℝ) ≤ ‖x‖ at hx
    have hx2 : ‖x‖ ≤ x^2/2 := by
      rw [Real.norm_eq_abs] at hx ⊢
      nlinarith [sq_abs x, mul_nonneg (sub_nonneg.mpr hx) (abs_nonneg x)]
    unfold C
    simp only [heatKernel,if_pos zero_lt_one,mul_one]
    have hE : Real.exp (-(x^2)/2) ≤ Real.exp (-‖x‖) := Real.exp_le_exp.mpr (by linarith)
    rw [show ‖x‖ * ((Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-(x^2)/2)) =
      (Real.sqrt (2*Real.pi))⁻¹ * (‖x‖*Real.exp (-(x^2)/2)) by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE (norm_nonneg _)) hC

theorem heat_scale {c : ℝ} (hc : 0 < c) (x : ℝ) :
    heatKernel ((c⁻¹)^2) x = c * heatKernel 1 (c*x) := by
  have hpos : 0 < (c⁻¹)^2 := by positivity
  simp only [heatKernel,if_pos hpos,if_pos zero_lt_one,mul_one,Real.sqrt_mul (show 0 ≤ 2*Real.pi by positivity),
    Real.sqrt_sq_eq_abs,abs_of_pos (inv_pos.mpr hc)]
  rw [mul_inv,inv_inv,show -(x^2)/(2*c⁻¹^2) = -((c*x)^2)/2 by field_simp]
  all_goals ring

def zeroLag (n : ℕ) : ℝ := (((n:ℝ)+1)⁻¹)^2

theorem zeroLag_pos (n : ℕ) : 0 < zeroLag n := by unfold zeroLag; positivity

theorem zeroLag_le_one (n : ℕ) : zeroLag n ≤ 1 := by
  unfold zeroLag
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have hden : 1 ≤ (n:ℝ)+1 := by linarith
  have h : ((n:ℝ)+1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hden
  nlinarith [inv_nonneg.mpr (show 0 ≤ (n:ℝ)+1 by positivity)]

/-- At every continuity point of a genuine integrable density, its
positive-lag state heat smoothing converges to that density along one
explicit decreasing sequence. This does not assume bounded densities. -/
theorem evolve_density_zeroLag {μ : FiniteMeasure ℝ} {g : ℝ → ℝ}
    (hμ : μ.toMeasure = volume.withDensity (fun y => ENNReal.ofReal (g y)))
    (hgn : ∀ y, 0 ≤ g y) (hmg : Measurable g) (hig : Integrable g) {x : ℝ}
    (hcg : ContinuousAt g x) :
    Tendsto (fun n => HeatStart.evolve μ (zeroLag n) x) atTop (𝓝 (g x)) := by
  have hφ : (∫ y, heatKernel 1 y) = 1 := by
    have h := integral_heatKernel_sub (t:=1) zero_lt_one 0
    simpa only [zero_sub,heatKernel_neg] using h
  have hp := tendsto_integral_comp_smul_smul_of_integrable' (μ:=volume)
    (φ:=heatKernel 1) (heatKernel_nonneg 1) hφ unit_heat_decay hig hcg
  have hn : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h := hp.comp hn
  apply h.congr
  intro n
  simp only [Function.comp_apply,Module.finrank_self,pow_one,smul_eq_mul]
  unfold HeatStart.evolve zeroLag
  rw [hμ,integral_withDensity_eq_integral_toReal_smul hmg.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with y
  rw [ENNReal.toReal_ofReal (hgn y),smul_eq_mul,heat_scale (show 0 < (n:ℝ)+1 by positivity),mul_comm]

end G04.Dual.Smooth
#print axioms G04.Dual.Smooth.unit_heat_decay
#print axioms G04.Dual.Smooth.heat_scale
#print axioms G04.Dual.Smooth.evolve_density_zeroLag
