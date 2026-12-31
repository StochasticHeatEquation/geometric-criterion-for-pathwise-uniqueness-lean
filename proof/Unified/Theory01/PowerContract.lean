import Unified.Theory01.PowerSource

open MeasureTheory Set Filter SheTheorem Unified.Absorption
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Theory01.PowerHeat

variable {α c R h t r A B d : ℝ} {v w g f : Field} {μ : Start}

/-- An explicit Lipschitz constant for the uncut equation. -/
def cost (α c R h : ℝ) := 3 * c * price α R * (h ^ beta α / beta α)

theorem cost_eq (α c R h : ℝ) :
    cost α c R h = (3 * α / beta α) * c * R^(α-1) * h^((3-α)/2) := by
  unfold cost price beta
  ring

theorem cost_nonneg (ha : 1 < α) (hu : α ≤ 2) (hc : 0 ≤ c) (hR : 0 ≤ R) (hh : 0 ≤ h) :
    0 ≤ cost α c R h := by
  have := beta_pos hu
  have := price_nonneg ha hR
  unfold cost
  positivity

theorem cost_mono (ha : 1 < α) (hu : α ≤ 2) (hc : 0 ≤ c) (hR : 0 ≤ R)
    (ht : t ∈ Ioc 0 h) : cost α c R t ≤ cost α c R h :=
  mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (Real.rpow_le_rpow ht.1.le ht.2 (beta_pos hu).le) (beta_pos hu).le)
    (mul_nonneg (by positivity) (price_nonneg ha hR))

theorem Slice.weaken {f : ℝ → ℝ} (p : Slice t A f) (e : A ≤ B) : Slice t B f :=
  ⟨p.integrable, fun x => (p.bound x).trans e⟩

theorem Slice.sub {f g : ℝ → ℝ} (p : Slice t A f) (q : Slice t B g) :
    Slice t (A+B) (f-g) := by
  refine ⟨p.integrable.sub q.integrable,fun x => ?_⟩
  have e : (∫ y, |(f-g) y|) ≤ (∫ y, |f y|) + ∫ y, |g y| := by
    rw [← integral_add p.integrable.abs q.integrable.abs]
    exact integral_mono (p.integrable.sub q.integrable).abs
      (p.integrable.abs.add q.integrable.abs) (fun y => abs_sub _ _)
  have s := mul_le_mul_of_nonneg_left (abs_sub (f x) (g x)) (Real.sqrt_nonneg t)
  simp only [Pi.sub_apply] at e ⊢
  linarith [p.bound x,q.bound x]

theorem Slice.of_loss (hu : α ≤ 2) (hc : 0 ≤ c) (p : Source α h A g) (ht : t ∈ Ioc 0 h)
    {f : ℝ → ℝ} (hm : Measurable f) (hf : ∀ x, |f x| ≤ c * loss g t x) :
    Slice t (c * (3 * A * (t ^ beta α / beta α))) f := by
  have b := (p.swap hu ht).1.const_mul c
  have hi : Integrable f := b.mono' hm.aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hf x)
  refine ⟨hi,fun x => ?_⟩
  refine (add_le_add (integral_mono hi.abs b hf)
    (mul_le_mul_of_nonneg_left (hf x) (Real.sqrt_nonneg _))).trans ?_
  rw [integral_const_mul, mul_left_comm (Real.sqrt t) c, ← mul_add]
  exact mul_le_mul_of_nonneg_left (p.bound hu ht x) hc

theorem contraction (ha : 1 < α) (hu : α ≤ 2) (hc : 0 ≤ c) (hR : 0 ≤ R)
    (p : Ball h R v) (q : Ball h R w) (e : Ball h d (v-w)) (μ : Start) :
    Ball h (cost α c R h * d) (step μ α c v - step μ α c w) := by
  have m : Measurable (Function.uncurry (step μ α c v - step μ α c w)) :=
    (step_meas p.measurable μ α c).sub (step_meas q.measurable μ α c)
  refine ⟨m,fun t ht => ?_⟩
  have hd : 0 ≤ d := le_trans (integral_nonneg (fun x => abs_nonneg _)) (e.slice t ht).mass
  have md : Measurable ((step μ α c v - step μ α c w) t) :=
    m.comp (f:=fun x => (t,x)) (measurable_const.prodMk measurable_id)
  refine (Slice.of_loss hu hc (gap_source ha hR p q e) ht md ?_).weaken ?_
  · intro x
    simp only [Pi.sub_apply,step,sub_sub_sub_cancel_left,← mul_sub,abs_mul,abs_of_nonneg hc]
    rw [abs_sub_comm]
    exact mul_le_mul_of_nonneg_left
      (loss_gap (p.source ha hR) (q.source ha hR) (gap_source ha hR p q e) hu ht x) hc
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (cost_mono ha hu hc hR ht) hd)
    exact le_of_eq (by unfold cost; ring)

theorem self_map (ha : 1 < α) (hu : α ≤ 2) (hc : 0 ≤ c) (hR : 0 ≤ R)
    (hm : 2 * μ.toMeasure.real univ ≤ R/2) (hs : cost α c R h ≤ 1/2)
    (p : Ball h R v) : Ball h R (step μ α c v) := by
  refine ⟨step_meas p.measurable μ α c, fun t ht => ?_⟩
  have b := p.source ha hR
  have m : Measurable (fun x => c * loss (reaction α v) t x) := by
    have l : Measurable (loss (reaction α v) t) :=
      (smoothed_measurable b.meas t).stronglyMeasurable.integral_prod_right'
        (ν:=volume.restrict (Ioo 0 t)) |>.measurable
    exact measurable_const.mul l
  have g := Slice.of_loss hu hc b ht m fun x =>
    le_of_eq (abs_of_nonneg (mul_nonneg hc (b.loss_nonneg t x)))
  refine (((heat_ball μ h).slice t ht).sub g).weaken ?_
  have hs' := mul_le_mul_of_nonneg_right ((cost_mono ha hu hc hR ht).trans hs) hR
  unfold cost at hs'
  linarith

def radius (M : ℝ) := 4 * (1+M)

theorem exists_horizon (hu : α ≤ 2) (c R : ℝ) :
    ∃ h : ℝ, 0 < h ∧ cost α c R h < 1/2 := by
  have ho : Continuous (cost α c R) := by
    unfold cost
    exact continuous_const.mul ((Real.continuous_rpow_const (beta_pos hu).le).div_const _)
  have hz : cost α c R 0 = 0 := by simp [cost,Real.zero_rpow (beta_pos hu).ne']
  have he : ∀ᶠ h in 𝓝[>] (0:ℝ), cost α c R h < 1/2 :=
    (ho.continuousWithinAt.tendsto).eventually (gt_mem_nhds (by rw [hz]; norm_num))
  have hp : ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < h := self_mem_nhdsWithin
  exact (hp.and he).exists

theorem uniform_ball (ha : 1 < α) (hu : α ≤ 2) (hc : 0 ≤ c) {M : ℝ} (hM : 0 ≤ M) :
    ∃ h : ℝ, 0 < h ∧ cost α c (radius M) h < 1/2 ∧
      ∀ μ : Start, μ.toMeasure.real univ ≤ M →
        (∀ v, Ball h (radius M) v → Ball h (radius M) (step μ α c v)) ∧
        ∀ v w d, Ball h (radius M) v → Ball h (radius M) w → Ball h d (v-w) →
          Ball h (cost α c (radius M) h * d) (step μ α c v - step μ α c w) := by
  obtain ⟨h,hh,hs⟩ := exists_horizon hu c (radius M)
  have hr : 0 ≤ radius M := by unfold radius; positivity
  refine ⟨h,hh,hs,fun μ hm => ⟨fun _ p => self_map ha hu hc hr ?_ hs.le p,
    fun _ _ _ p q e => contraction ha hu hc hr p q e μ⟩⟩
  unfold radius
  linarith

end Unified.Theory01.PowerHeat
