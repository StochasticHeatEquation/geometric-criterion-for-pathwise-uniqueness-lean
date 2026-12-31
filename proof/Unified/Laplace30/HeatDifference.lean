import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Unified.Laplace30.TranslateL1

open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open Unified.Theory12 Unified.HeatStart
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Laplace30.WhiteGrid
open Shift.Endpoint
set_option maxHeartbeats 320000
variable {g : ℝ → ℝ}

def translateCost (g : ℝ → ℝ) (t : ℝ) (z : ℝ × ℝ) :=
  heatKernel t z.2 * (g (z.1-z.2) - g z.1)

theorem kernel_basic {t : ℝ} (ht : 0 < t) :
    Integrable (heatKernel t) ∧ (∫ x, heatKernel t x) = 1 := by
  constructor
  · simpa only [zero_sub,heatKernel_neg] using integrable_heatKernel_sub ht 0
  · simpa only [zero_sub,heatKernel_neg] using integral_heatKernel_sub ht 0

theorem cost_slice {t : ℝ} (y : ℝ) :
    (∫ x, ‖translateCost g t (x,y)‖) = heatKernel t y * gapShift g y := by
  simp only [translateCost,norm_mul,Real.norm_of_nonneg (heatKernel_nonneg t y),
    gapShift,integral_const_mul]

theorem translateCost_integrable {t : ℝ} (ht : 0 < t) (hg : Integrable g)
    (mg : Measurable g) : Integrable (translateCost g t) (volume.prod volume) := by
  have hme : Measurable (translateCost g t) :=
    ((continuous_heatKernel ht).measurable.comp measurable_snd).mul
      ((mg.comp (measurable_fst.sub measurable_snd)).sub (mg.comp measurable_fst))
  refine (integrable_prod_iff' hme.aestronglyMeasurable).mpr ⟨?_,?_⟩
  · refine ae_of_all _ fun y => ?_
    have hi : Integrable (fun x => g (x-y)) :=
      (sub_right_preserving y).integrable_comp_of_integrable hg
    exact (hi.sub hg).const_mul (heatKernel t y)
  · simp_rw [cost_slice]
    obtain ⟨G,e,_⟩ := gapShift_bound hg
    simp_rw [←e]
    exact (kernel_basic ht).1.mul_bdd G.continuous.aestronglyMeasurable
      (ae_of_all _ G.norm_coe_le_norm)

theorem translateCost_identity {ν : FiniteMeasure ℝ} {v : ℝ → ℝ≥0}
    (mv : Measurable v) (hv : ν.toMeasure = Paths.densityMeasure v)
    {t : ℝ} (ht : 0 < t) {x : ℝ}
    (hi : Integrable (fun y => translateCost (fun z => (v z : ℝ)) t (x,y))) :
    evolve ν t x - (v x:ℝ) = ∫ y, translateCost (fun z => (v z : ℝ)) t (x,y) := by
  rw [sub_eq_iff_eq_add]
  have e : evolve ν t x = ∫ y, heatKernel t y * (v (x-y):ℝ) := by
    rw [evolve,hv,Paths.densityMeasure,integral_withDensity_eq_integral_smul mv,
      ←integral_sub_left_eq_self (fun y => heatKernel t y * (v (x-y):ℝ)) volume x]
    simp only [NNReal.smul_def,smul_eq_mul,sub_sub_cancel,mul_comm]
  have hc : (∫ y, heatKernel t y * (v x:ℝ)) = (v x:ℝ) := by
    rw [integral_mul_const,(kernel_basic ht).2,one_mul]
  rw [e,←show (∫ y, translateCost (fun z => (v z:ℝ)) t (x,y)) +
      (∫ y, heatKernel t y * (v x:ℝ)) =
      (∫ y, translateCost (fun z => (v z:ℝ)) t (x,y)) + (v x:ℝ) by rw [hc],
    ←integral_add hi ((kernel_basic ht).1.mul_const (v x:ℝ))]
  apply integral_congr_ae
  filter_upwards with y
  unfold translateCost
  ring

end Unified.Laplace30.WhiteGrid
