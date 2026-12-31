import Unified.Theory01.PowerContract

open MeasureTheory Set Filter SheTheorem Unified.Absorption
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Theory01.PowerHeat

variable {α c R h t r A B d : ℝ} {v w g f : Field} {μ : Start}

structure Setup (α c h R : ℝ) (μ : Start) : Prop where
  lower : 1 < α
  upper : α ≤ 2
  coeff : 0 ≤ c
  horizon : 0 < h
  rad : 0 ≤ R
  mass : 2 * μ.toMeasure.real univ ≤ R
  small : cost α c R h ≤ 1/2

structure Cone (μ : Start) (h : ℝ) (v : Field) : Prop where
  meas : Measurable (Function.uncurry v)
  range : ∀ t ∈ Ioc 0 h, ∀ x, v t x ∈ Icc 0 (heat μ t x)

theorem zero_cone (μ : Start) (h : ℝ) : Cone μ h 0 :=
  ⟨measurable_const, fun t _ x => ⟨le_rfl, HeatStart.nonneg μ t x⟩⟩

theorem Setup.ball (s : Setup α c h R μ) (p : Cone μ h v) : Ball h R v := by
  refine ⟨p.meas,fun t ht => ?_⟩
  have e := (heat_ball μ h).slice t ht
  have hm : Measurable (v t) := p.meas.comp (f:=fun y => (t,y)) (measurable_const.prodMk measurable_id)
  have hi := e.integrable.mono_nonneg hm.aestronglyMeasurable
    (ae_of_all _ fun y => (p.range t ht y).1) (ae_of_all _ fun y => (p.range t ht y).2)
  have b (x : ℝ) : |v t x| ≤ |heat μ t x| :=
    (abs_of_nonneg (p.range t ht x).1).le.trans ((p.range t ht x).2.trans (le_abs_self _))
  exact ⟨hi, fun x => (add_le_add (integral_mono hi.abs e.integrable.abs b)
    (mul_le_mul_of_nonneg_left (b x) (Real.sqrt_nonneg _))).trans ((e.bound x).trans s.mass)⟩

/-- The heat semigroup preserves a relative bound even at an atomic
initial measure. This avoids introducing an auxiliary killing equation. -/
theorem Source.relative (p : Source α h A g) (hu : α ≤ 2)
    (e : ∀ r ∈ Ioc 0 h, ∀ y, g r y ≤ B * weight α r * heat μ r y)
    (ht : t ∈ Ioc 0 h) (x : ℝ) :
    loss g t x ≤ B * (t ^ beta α / beta α) * heat μ t x := by
  have i := ((weight_int hu ht.1).const_mul B).mul_const (heat μ t x)
  refine (integral_mono_ae (p.outer hu ht x) i ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hp := sub_pos.mpr hr.2
    have hi : Integrable (fun y => heatKernel (t-r) (x-y) * heat μ r y) :=
      (HeatStart.integrable μ hr.1).bdd_mul
        ((continuous_heatKernel hp).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
        (ae_of_all _ fun y => by
          rw [Real.norm_of_nonneg (heatKernel_nonneg _ _)]
          exact heatKernel_le_at_zero hp _)
    refine (integral_mono (p.inner ht.2 x hr) (hi.const_mul (B * weight α r)) ?_).trans_eq ?_
    · intro y
      dsimp only
      rw [mul_left_comm (B * weight α r)]
      exact mul_le_mul_of_nonneg_left (e r ⟨hr.1,hr.2.le.trans ht.2⟩ y) (heatKernel_nonneg _ _)
    rw [integral_const_mul]
    unfold heat
    rw [HeatStart.semigroup μ hp hr.1,sub_add_cancel]
  rw [integral_mul_const,integral_const_mul,weight_mass hu ht.1]

theorem Setup.discount (s : Setup α c h R μ) (ht : t ∈ Ioc 0 h) :
    c * price α R * (t ^ beta α / beta α) ≤ 1/2 := by
  have e := (cost_mono s.lower s.upper s.coeff s.rad ht).trans s.small
  have z := cost_nonneg s.lower s.upper s.coeff s.rad ht.1.le
  unfold cost at e z
  linarith

theorem Setup.preserve (s : Setup α c h R μ) (p : Cone μ h v) :
    Cone μ h (step μ α c v) := by
  have b := s.ball p
  have u := b.source s.lower s.rad
  refine ⟨step_meas p.meas μ α c, fun t ht x => ⟨sub_nonneg.mpr ?_,
    sub_le_self _ (mul_nonneg s.coeff (u.loss_nonneg t x))⟩⟩
  have e (r) (hr : r ∈ Ioc 0 h) (y) :
      reaction α v r y ≤ price α R * weight α r * heat μ r y := by
    refine (rx_est s.lower s.rad hr.1 ((b.slice r hr).uniform hr.1 y)).trans ?_
    rw [abs_of_nonneg (p.range r hr y).1]
    exact mul_le_mul_of_nonneg_left (p.range r hr y).2
      (mul_nonneg (price_nonneg s.lower s.rad) (weight_nonneg α hr.1.le))
  refine (mul_le_mul_of_nonneg_left (u.relative s.upper e ht x) s.coeff).trans ?_
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_of_le_one_left (HeatStart.nonneg μ _ _) ((s.discount ht).trans (by norm_num))

theorem gap_control (ha : 1 < α) (hR : 0 ≤ R) (p : Ball h R v) (q : Ball h R w)
    (hr : r ∈ Ioc 0 h) (y : ℝ) :
    gap α v w r y ≤ price α R * weight α r * |v r y - w r y| := by
  rw [← price_scale α hR hr.1]
  exact increment ha ((p.slice r hr).uniform hr.1 y) ((q.slice r hr).uniform hr.1 y)

/-- Any two ball members have a ball difference, even without a small
distance hypothesis. -/
theorem Ball.difference (p : Ball h R v) (q : Ball h R w) : Ball h (R+R) (v-w) :=
  ⟨p.measurable.sub q.measurable,fun t ht => (p.slice t ht).sub (q.slice t ht)⟩

theorem Setup.relative_step (s : Setup α c h R μ) (p : Cone μ h v) (q : Cone μ h w)
    (hd : 0 ≤ d) (e : ∀ r ∈ Ioc 0 h, ∀ y, |v r y - w r y| ≤ heat μ r y * d)
    (ht : t ∈ Ioc 0 h) (x : ℝ) :
    |step μ α c v t x - step μ α c w t x| ≤ heat μ t x * (d * (1/2)) := by
  have pv := s.ball p
  have pw := s.ball q
  have u := gap_source s.lower s.rad pv pw (pv.difference pw)
  have b (r) (hr : r ∈ Ioc 0 h) (y) :
      gap α v w r y ≤ price α R * d * weight α r * heat μ r y := by
    refine (gap_control s.lower s.rad pv pw hr y).trans ?_
    refine (mul_le_mul_of_nonneg_left (e r hr y)
      (mul_nonneg (price_nonneg s.lower s.rad) (weight_nonneg α hr.1.le))).trans_eq ?_
    ring
  unfold step
  rw [sub_sub_sub_cancel_left,← mul_sub, abs_mul, abs_of_nonneg s.coeff,abs_sub_comm]
  have z := loss_gap (pv.source s.lower s.rad) (pw.source s.lower s.rad) u s.upper ht x
  refine (mul_le_mul_of_nonneg_left (z.trans (u.relative s.upper b ht x)) s.coeff).trans ?_
  have m := mul_le_mul_of_nonneg_left (s.discount ht) (mul_nonneg (HeatStart.nonneg μ t x) hd)
  unfold heat
  linarith

end Unified.Theory01.PowerHeat
