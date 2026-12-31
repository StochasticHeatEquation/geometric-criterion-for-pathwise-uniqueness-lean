import Unified.Theory08.ProfileIBP
import Unified.Theory08.Primitive

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Unified.Theory08

variable {B : ℝ → ℝ} {z : ℝ}

theorem LogBounds.interval (hlog : LogBounds B) (hc : ContinuousOn B (Ioi 0))
    (y : ℝ) (hy : 0 < y) : IntervalIntegrable B volume 0 y := by
  obtain ⟨M,hM⟩ := hlog
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hy.le]
  have hi : IntegrableOn (fun _ : ℝ => M) (Ioc 0 y) := integrableOn_const
  refine hi.integrable.mono'
    ((hc.mono (show Ioc (0:ℝ) y ⊆ Ioi 0 from Ioc_subset_Ioi_self)).aestronglyMeasurable
      measurableSet_Ioc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [Real.norm_eq_abs]
  exact (hM x hx.1).1

theorem primitive_stable (α : Stable.Index) (hz : 0 < z)
    (hb : ContDiffOn ℝ 2 B (Ioi 0)) (hlog : LogBounds B) (n : Measure ℝ) (t : ℝ) :
    let u := relative (primitive B) z n t
    IntegrableOn (fun x => compError u x * Stable.density α x) (Ioi 0) ∧
    levy α u = (∫ x in Ioi (0:ℝ), x^(1-α.val) * (delta B (z*(1+x))/(1+x))) /
      Real.Gamma (2-α.val) := by
  intro u
  have hi := hlog.interval hb.continuousOn
  obtain ⟨M,hM⟩ := hlog
  have hd (x : ℝ) (hx : 0 ≤ x) : HasDerivAt u (B (z*(1+x))) x :=
    primitive_hasDeriv hz hi hb.continuousOn n t hx
  have hu : ContDiffOn ℝ 2 u (Ici 0) := by
    apply (contDiffOn_succ_iff_derivWithin (n := 1) (uniqueDiffOn_Ici 0)).mpr
    refine ⟨fun x hx => (hd x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    have hf : ContDiffOn ℝ 1 (fun x : ℝ => z*(1+x)) (Ici 0) := by fun_prop
    have hh := (show ContDiffOn ℝ 1 B (Ioi 0) from hb.of_le (by norm_num)).comp hf (by
      intro x hx
      change 0 ≤ x at hx
      change 0 < z*(1+x)
      positivity)
    exact hh.congr fun x hx => (hd x hx).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 x hx)
  have h2 (x : ℝ) (hx : 0 < x) :
      (1+x) * deriv (deriv u) x = delta B (z*(1+x)) := by
    have he : deriv u =ᶠ[𝓝 x] (fun r : ℝ => B (z*(1+r))) := by
      filter_upwards [Ioi_mem_nhds hx] with r hr
      exact (hd r hr.le).deriv
    have hp : 0 < z*(1+x) := by positivity
    have d := (hb.differentiableOn (by norm_num)).differentiableAt (Ioi_mem_nhds hp)
    have d' := d.hasDerivAt.comp x (((hasDerivAt_id' x).const_add 1).const_mul z)
    rw [(d'.congr_of_eventuallyEq he).deriv, delta]
    ring
  have hi2 := curvature_integrable α hu (L := M) (fun x hx => by
    rw [h2 x hx]
    exact (hM _ (by positivity)).2.1)
  have hl : ∃ L : ℝ, ∀ x : ℝ, 1 < x → ‖compError u x‖ ≤ L*x := by
    refine ⟨M+|rightD u 0|, fun x hx => ?_⟩
    have hx' := lt_trans zero_lt_one hx
    have hh := norm_image_sub_le_of_norm_deriv_le_segment' (a := (0:ℝ)) (b := x)
      (f := u) (f' := fun y => B (z*(1+y))) (C := M)
      (fun y hy => (hd y hy.1).hasDerivWithinAt)
      (fun y hy => by
        have hy' := hy.1
        rw [Real.norm_eq_abs]
        exact (hM _ (by positivity)).1) x ⟨hx'.le,le_rfl⟩
    rw [sub_zero, Real.norm_eq_abs] at hh
    rw [compError, Real.norm_eq_abs]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos hx', add_mul, mul_comm |rightD u 0|]
    exact add_le_add hh le_rfl
  have htail : ∃ N : ℝ, ∀ᶠ x in atTop, |deriv u x - rightD u 0| ≤ N := by
    refine ⟨M + |rightD u 0|, ?_⟩
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    rw [(hd x hx.le).deriv]
    exact (abs_sub _ _).trans (add_le_add (hM _ (by positivity)).1 le_rfl)
  refine ⟨stable_integrable α hu hl, (levy_ibp α hu hl htail hi2).trans ?_⟩
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  change 0 < x at hx
  dsimp only
  rw [← h2 x hx, mul_div_cancel_left₀ _ (by positivity : 1+x ≠ 0)]

end Unified.Theory08
