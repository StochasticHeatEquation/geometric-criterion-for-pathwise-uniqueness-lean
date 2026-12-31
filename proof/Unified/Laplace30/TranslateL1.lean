import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Unified.Theory12.LatticePass

open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open Unified.Theory12 Unified.HeatStart
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Laplace30.WhiteGrid
open Shift.Endpoint
set_option maxHeartbeats 1200000
variable {g : ℝ → ℝ}

/- L1 translation modulus of the density. -/
def gapShift (g : ℝ → ℝ) (y : ℝ) := ∫ x, ‖g (x-y) - g x‖

theorem sub_right_preserving (y : ℝ) :
    MeasurePreserving (fun x : ℝ => x-y) volume volume := by
  have h := (volume.measurePreserving_sub_left (-y)).comp
    (volume.measurePreserving_sub_left (0:ℝ))
  have e : (fun t : ℝ => -y-t) ∘ (fun t : ℝ => 0-t) = fun t => t-y := by
    ext x
    simp only [Function.comp_apply]
    ring
  rw [e] at h
  exact h

theorem gapShift_cont (hg : Integrable g) : Continuous (gapShift g) := by
  let F : ℝ → C(ℝ,ℝ) := fun y => ⟨fun x => x-y,by fun_prop⟩
  have cf : Continuous F := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : ℝ × ℝ => p.2-p.1)
    fun_prop
  have hv := memLp_one_iff_integrable.mpr hg
  let v := hv.toLp g
  have h := (continuous_const (y := v)).compMeasurePreservingLp cf
    sub_right_preserving ENNReal.one_ne_top
  refine ((h.sub (continuous_const (y := v))).norm).congr ?_
  intro y
  let u := Lp.compMeasurePreserving _ (sub_right_preserving y) v
  change ‖u - v‖ = ∫ x, ‖g (x-y) - g x‖
  rw [L1.norm_def,← integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable (u-v))]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub u v, Lp.coeFn_compMeasurePreserving v (sub_right_preserving y),
    hv.coeFn_toLp,(sub_right_preserving y).quasiMeasurePreserving.ae hv.coeFn_toLp]
    with x hx hu hv' hx'
  change u x = v (x-y) at hu
  change v x = g x at hv'
  change v (x-y) = g (x-y) at hx'
  rw [hx,Pi.sub_apply,hu,hv',hx']

theorem gapShift_le (hg : Integrable g) (y : ℝ) : gapShift g y ≤ 2 * ∫ x, ‖g x‖ := by
  have hi : Integrable (fun x => g (x-y)) :=
    (sub_right_preserving y).integrable_comp_of_integrable hg
  have h := integral_mono (hi.sub hg).norm (hi.norm.add hg.norm)
    (fun x => norm_sub_le (g (x-y)) (g x))
  simp only [Pi.sub_apply,Pi.add_apply] at h
  rw [integral_add hi.norm hg.norm,integral_sub_right_eq_self (fun x => ‖g x‖) y] at h
  exact h.trans_eq (two_mul _).symm

theorem gapShift_bound (hg : Integrable g) :
    ∃ G : ℝ →ᵇ ℝ, (∀ y, G y = gapShift g y) ∧ G 0 = 0 := by
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup (gapShift g)
    (gapShift_cont hg) (2*∫ x, ‖g x‖) ?_,fun _ => rfl,?_⟩
  · intro y
    rw [Real.norm_of_nonneg (show 0 ≤ gapShift g y from
      integral_nonneg (fun _ => norm_nonneg _))]
    exact gapShift_le hg y
  · change gapShift g 0 = 0
    simp [gapShift]

end Unified.Laplace30.WhiteGrid
