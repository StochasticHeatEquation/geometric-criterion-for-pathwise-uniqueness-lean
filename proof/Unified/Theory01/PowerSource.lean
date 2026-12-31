import Unified.Theory01.PowerKernel

open MeasureTheory Set Filter SheTheorem Unified.Absorption
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Theory01.PowerHeat

variable {α c R h t r A B d : ℝ} {v w g f : Field} {μ : Start}

def gap (α : ℝ) (v w : Field) : Field := fun t y => |reaction α v t y - reaction α w t y|

theorem joint_step {V : Family} (p : Joint V) (α c : ℝ) :
    Joint (fun μ => step μ α c (V μ)) := by
  have b : Joint (fun μ => reaction α (V μ)) := by
    unfold Joint at p ⊢
    unfold reaction
    exact (measurable_const.max p).pow_const _
  have e : Joint (fun μ => loss (reaction α (V μ))) := by
    simpa only [Joint,damp, neg_zero, zero_mul, Real.exp_zero, one_mul, loss] using b.dampMeas 0
  have u := joint_heat
  unfold Joint at u e ⊢
  exact u.sub (measurable_const.mul e)

theorem step_meas (p : Measurable (Function.uncurry v)) (μ : Start) (α c : ℝ) :
    Measurable (Function.uncurry (step μ α c v)) := by
  have e : Joint (fun _ => v) := p.comp (f:=@Prod.snd Start (ℝ × ℝ)) measurable_snd
  exact (joint_step e α c).sectionMeas μ

theorem rx_pos (α : ℝ) (v : Field) (r y : ℝ) : 0 ≤ reaction α v r y :=
  Real.rpow_nonneg (le_max_left _ _) _

theorem rx_meas (p : Measurable (Function.uncurry v)) (α : ℝ) :
    Measurable (Function.uncurry (reaction α v)) :=
  (measurable_const.max p).pow_const _

theorem controlled (v : Field) (g : Field) (p : Ball h d v)
    (hA : 0 ≤ A) (m : Measurable (Function.uncurry g)) (z : ∀ r y, 0 ≤ g r y)
    (e : ∀ r ∈ Ioc 0 h, ∀ y, g r y ≤ A * weight α r * |v r y|) :
    Source α h (A*d) g := by
  have i (r) (hr : r ∈ Ioc 0 h) : Integrable (g r) :=
    ((p.slice r hr).integrable.abs.const_mul (A * weight α r)).mono_nonneg
      (m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all _ (z r)) (ae_of_all _ (e r hr))
  refine ⟨m,z,i,?_,?_⟩
  · intro r hr
    refine (integral_mono (i r hr)
      ((p.slice r hr).integrable.abs.const_mul (A * weight α r)) (e r hr)).trans ?_
    rw [integral_const_mul, mul_right_comm A d]
    exact mul_le_mul_of_nonneg_left (p.slice r hr).mass (mul_nonneg hA (weight_nonneg α hr.1.le))
  · intro r hr y
    refine (mul_le_mul_of_nonneg_left (e r hr y) (Real.sqrt_nonneg r)).trans ?_
    rw [mul_left_comm, mul_right_comm A d]
    exact mul_le_mul_of_nonneg_left ((p.slice r hr).point y) (mul_nonneg hA (weight_nonneg α hr.1.le))

theorem rx_est (ha : 1 < α) (hR : 0 ≤ R) (ht : 0 < t) {x : ℝ}
    (hx : |x| ≤ R / Real.sqrt t) :
    max 0 x ^ α ≤ price α R * weight α t * |x| := by
  have e := increment ha hx (y:=0) (by rw [abs_zero]; positivity)
  rw [max_self,Real.zero_rpow (show α ≠ 0 by linarith),sub_zero,sub_zero,
    abs_of_nonneg (Real.rpow_nonneg (le_max_left (0:ℝ) x) α), price_scale α hR ht] at e
  exact e

theorem Ball.source (p : Ball h R v) (ha : 1 < α) (hR : 0 ≤ R) :
    Source α h (price α R * R) (reaction α v) :=
  controlled v _ p (price_nonneg ha hR) (rx_meas p.measurable α) (rx_pos α v)
    fun r hr y => rx_est ha hR hr.1 ((p.slice r hr).uniform hr.1 y)

theorem gap_source (ha : 1 < α) (hR : 0 ≤ R) (p : Ball h R v) (q : Ball h R w)
    (e : Ball h d (v-w)) : Source α h (price α R*d) (gap α v w) := by
  refine controlled _ _ e (price_nonneg ha hR)
    (continuous_abs.measurable.comp ((rx_meas p.measurable α).sub (rx_meas q.measurable α))) (fun _ _ => abs_nonneg _) ?_
  intro r hr y
  rw [← price_scale α hR hr.1]
  exact increment ha ((p.slice r hr).uniform hr.1 y) ((q.slice r hr).uniform hr.1 y)

theorem loss_gap (p : Source α h A g) (q : Source α h B f)
    (e : Source α h d (fun r y => |g r y - f r y|)) (hu : α ≤ 2)
    (ht : t ∈ Ioc 0 h) (x : ℝ) :
    |loss g t x - loss f t x| ≤ loss (fun r y => |g r y - f r y|) t x := by
  unfold loss
  rw [← integral_sub (p.outer hu ht x) (q.outer hu ht x)]
  refine (abs_integral_le_integral_abs).trans
    (integral_mono_ae (((p.outer hu ht x).sub (q.outer hu ht x)).abs) (e.outer hu ht x) ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  simp only [smoothed]
  rw [← integral_sub (p.inner ht.2 x hr) (q.inner ht.2 x hr)]
  refine abs_integral_le_integral_abs.trans_eq ?_
  simp_rw [← mul_sub, abs_mul, abs_of_nonneg (heatKernel_nonneg _ _)]

end Unified.Theory01.PowerHeat
