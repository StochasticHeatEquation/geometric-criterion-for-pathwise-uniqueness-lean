import Unified.DotTakeover.Halfline.HalflineKilledFixed
open Filter Set MeasureTheory Unified Unified.Absorption SheTheorem
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEClosed.Actual.Takeover.Halfline
open Group15V2.Halfline Stable Driven Unsmoothed
theorem marked_remove_rate {C c t : ℝ} (hC : 0 < C)
    (A w g : ℝ → ℝ) (v : ℝ)
    (hA : IntegrableOn A (Ioo 0 t))
    (hw : IntegrableOn w (Ioo 0 t)) (hg : IntegrableOn g (Ioo 0 t))
    (hm : Measurable (fun r => C*w r - c*g r))
    (hv : v = A t + ∫ r in Ioo 0 t, Real.exp (-C*(t-r)) * (C*w r - c*g r))
    (hcomp : ∀ s ∈ Ioo 0 t, w s = A s +
      ∫ r in Ioo 0 s, Real.exp (-C*(s-r)) * (C*w r - c*g r)) :
    v = A t + C * (∫ r in Ioo 0 t, A r) - c * ∫ r in Ioo 0 t, g r := by
  have hi : IntegrableOn (fun r => C*w r - c*g r) (Ioo 0 t) :=
    (hw.const_mul C).sub (hg.const_mul c)
  have he := time_cancellation hC hm hi
  have heq : (∫ s in Ioo 0 t, ∫ r in Ioo 0 s, Real.exp (-C*(s-r)) * (C*w r - c*g r)) =
      ∫ s in Ioo 0 t, w s - A s := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    linarith [hcomp s hs]
  rw [heq,integral_sub hw hA, integral_sub (hw.const_mul C) (hg.const_mul c),
    integral_const_mul,integral_const_mul] at he
  linarith only [he,hv]

theorem slices_excessive {H : Set ℝ} {d t x : ℝ} {u a : Driven.Profile}
    (side : H = Ioi d ∨ H = Iio d) (mu : Measurable (Function.uncurry u))
    (pos : ∀ r, 0 < r → ∀ y, 0 ≤ u r y)
    (hle : ∀ r, 0 < r → ∀ y, u r y ≤ a r y)
    (ha : Excessive a) :
    Slices H d t x (Function.uncurry u) (a t x) := by
  have cmp (r : ℝ) (hr : r ∈ Ioo 0 t) (y : ℝ) :
      killed H d (t-r) x y * u r y ≤ heatKernel (t-r) (x-y) * a r y :=
    mul_le_mul (killed_bounds side (sub_pos.mpr hr.2) x y).2 (hle r hr.1 y)
      (pos r hr.1 y) (heatKernel_nonneg _ _)
  have mem (r : ℝ) (hr : r ∈ Ioo 0 t) : Integrable (fun y => killed H d (t-r) x y * u r y) := by
    have mk : Measurable (killed H d (t-r) x) := km (open_side side).measurableSet d
      (u:=fun _ : ℝ => t-r) (x:=fun _ => x) (y:=id) measurable_const measurable_const measurable_id
    have m : Measurable (u r) := mu.comp (measurable_const.prodMk measurable_id)
    refine (ha.space t r hr x).mono' (mk.mul m).aestronglyMeasurable ?_
    filter_upwards with y
    rw [Real.norm_of_nonneg (mul_nonneg (killed_bounds side (sub_pos.mpr hr.2) x y).1 (pos r hr.1 y))]
    exact cmp r hr y
  exact ⟨side,mu,pos,mem,fun r hr =>
    (integral_mono (mem r hr) (ha.space t r hr x) (cmp r hr)).trans (ha.le t r hr x)⟩

theorem actual_killed_slices {H : Set ℝ} {d t x : ℝ} (p : Scheme) (hu : p.A = univ)
    {β σ : FiniteMeasure ℝ} (side : H = Ioi d ∨ H = Iio d)
    (hb : ∀ᵐ y ∂β.toMeasure, y ∈ H) (hle : β.toMeasure ≤ σ.toMeasure)
    {M : Tape} (hs : Sparse M) :
    Slices H d t x (Function.uncurry (killedField H d p β M)) (forcing p σ 0 M (field p σ 0 M) t x) := by
  let F := field p σ 0 M
  have h (r : ℝ) (hr : 0 < r) (y : ℝ) := actual_killed_domination p hu side hb hle hs (r,y)
  exact slices_excessive side
    ((killed_field_meas H d p β (open_side side).measurableSet).comp
      (measurable_const.prodMk measurable_id)) (fun r hr y => (h r hr y).1)
    (fun r hr y => (h r hr y).2.trans (by
      have he := (finite_solution_nonneg p σ le_rfl hs hr y).2
      rw [he]
      apply sub_le_self
      exact mul_nonneg p.drift (setIntegral_nonneg measurableSet_Ioo fun s hs =>
        integral_nonneg fun z => mul_nonneg (heatKernel_nonneg _ _) ((Joint.evolution p).bounds _ _).1)))
    (forcing_nonneg p σ le_rfl hs F)

#print axioms marked_remove_rate
#print axioms actual_killed_slices
end SHEClosed.Actual.Takeover.Halfline
