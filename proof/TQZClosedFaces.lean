import TQZTensor
import Box14

/-! Boundary derivatives of the fixed tensor on the original closed box.
No strict interior condition is imposed on the support at h = 2 or |x| = 1. -/
noncomputable section
open MeasureTheory Set Filter Gen.Par.Physical
open scoped Topology ContDiff NNReal
namespace Unified.QuantZoom

variable {φ : ℝ → ℝ} {d a : ℝ}

theorem fixed_zero_below (hs : tsupport φ ⊆ Icc d 2) {y : ℝ} (hy : y < d) :
    φ y = 0 := by
  by_contra ne
  exact hy.not_ge (hs (subset_closure (show y ∈ Function.support φ from ne))).1

theorem fixed_smooth (hf : ContDiffOn ℝ ∞ φ (Ioi 0)) (hd : 0 < d)
    (hs : tsupport φ ⊆ Icc d 2) : ContDiff ℝ ∞ φ := by
  refine contDiff_iff_contDiffAt.mpr fun y => ?_
  by_cases h : 0 < y
  · exact hf.contDiffAt (Ioi_mem_nhds h)
  have hy : y < d := (le_of_not_gt h).trans_lt hd
  have e : φ =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [Iio_mem_nhds hy] with z hz
    exact fixed_zero_below hs hz
  exact contDiff_const.contDiffAt.congr_of_eventuallyEq e

theorem fixed_zero_two (hf : Continuous φ) (hs : tsupport φ ⊆ Icc d 2) :
    φ 2 = 0 := by
  have eq : EqOn φ (fun _ => 0) (Ioi (2 : ℝ)) := by
    intro y hy
    by_contra ne
    exact (mem_Ioi.mp hy).not_ge (hs (subset_closure (show y ∈ Function.support φ from ne))).2
  have edge : (2 : ℝ) ∈ closure (Ioi (2 : ℝ)) := by rw [closure_Ioi, mem_Ici]
  exact eq.closure hf continuous_const edge

theorem fixed_bump_edge (x : ℝ) (hx : 1 ≤ x^2) :
    bump x = 0 ∧ deriv bump x = 0 := by
  have e : bump x = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  have loc : IsLocalMin bump x := by
    filter_upwards with y
    exact e.le.trans (Real.smoothTransition.nonneg _)
  exact ⟨e, loc.deriv_eq_zero⟩

theorem fixed_scale_face (hf : ContDiffOn ℝ ∞ φ (Ioi 0)) (hd : 0 < d)
    (hs : tsupport φ ⊆ Icc d 2) (ha : a < d) (t x : ℝ) :
    ScaleFace a 2 (tensor12 φ) (tensorH12 φ) t x := by
  have hc := fixed_smooth hf hd hs
  obtain ⟨diff, smooth⟩ := contDiff_infty_iff_deriv.mp hc
  refine ⟨fun y _ => (diff y).hasDerivAt.mul_const (χ (t,x)),
    (smooth.continuous.mul continuous_const).intervalIntegrable _ _, ?_, ?_⟩
  · simp only [tensor12, fixed_zero_below hs ha, zero_mul]
  · simp only [tensor12, fixed_zero_two hc.continuous hs, zero_mul]

theorem fixed_space_face (φ : ℝ → ℝ) (t h : ℝ) :
    SpaceFace 1 (tensor12 φ) (tensorX12 φ) (tensorXX12 φ) t h := by
  obtain ⟨diff, smooth⟩ := contDiff_infty_iff_deriv.mp bump_smooth
  obtain ⟨diff', smooth'⟩ := contDiff_infty_iff_deriv.mp smooth
  have l := fixed_bump_edge (-1) (by norm_num)
  have r := fixed_bump_edge 1 (by norm_num)
  have cn : Continuous (fun y => φ h * (bump (t-2) * deriv (deriv bump) y)) :=
    (show Continuous (fun _ : ℝ => φ h) from continuous_const).mul ((show Continuous (fun _ : ℝ => bump (t-2)) from continuous_const).mul smooth'.continuous)
  refine ⟨fun x _ => ((diff x).hasDerivAt.const_mul (bump (t-2))).const_mul (φ h),
    fun x _ => ((diff' x).hasDerivAt.const_mul (bump (t-2))).const_mul (φ h),
    cn.intervalIntegrable (-1) 1,
    ?_, ?_, ?_, ?_⟩ <;>
    simp only [tensor12, tensorX12, χ, l.1, r.1, l.2, r.2, mul_zero]

theorem fixed_time_face (φ : ℝ → ℝ) (x h : ℝ) :
    TimeFace 4 (tensor12 φ) (tensorT12 φ) x h := by
  obtain ⟨diff, smooth⟩ := contDiff_infty_iff_deriv.mp bump_smooth
  refine ⟨fun t _ => ?_, ?_, ?_, ?_⟩
  · have e := (((diff (t-2)).hasDerivAt.comp t ((hasDerivAt_id' t).sub_const 2)).mul_const
      (bump x)).const_mul (φ h)
    simpa only [Function.comp_def, mul_one, tensor12, tensorT12, χ, χs] using e
  · simp only [tensor12, χ, (fixed_bump_edge (0-2) (by norm_num)).1, zero_mul, mul_zero]
  · simp only [tensor12, χ, (fixed_bump_edge (4-2) (by norm_num)).1, zero_mul, mul_zero]
  · have cont : Continuous (fun t : ℝ => φ h * (deriv bump (t-2) * bump x)) :=
      (show Continuous (fun _ : ℝ => φ h) from continuous_const).mul
        ((smooth.continuous.comp (continuous_id.sub (show Continuous (fun _ : ℝ => (2:ℝ)) from continuous_const))).mul
          (show Continuous (fun _ : ℝ => bump x) from continuous_const))
    exact (cont.continuousOn.integrableOn_compact (isCompact_Icc (a := 0) (b := 4))).mono_set
      Ioc_subset_Icc_self

theorem fixed_box (hf : ContDiffOn ℝ ∞ φ (Ioi 0)) (hp : ∀ y, 0 ≤ φ y)
    (hd : 0 < d) (hs : tsupport φ ⊆ Icc d 2) (ha : a < d) :
    ∃ K, TestBox a 2 1 4 (tensor12 φ) (tensorH12 φ) (tensorT12 φ)
      (tensorX12 φ) (tensorXX12 φ) K := by
  have hc := (fixed_smooth hf hd hs).continuous
  have comp : HasCompactSupport φ := HasCompactSupport.of_support_subset_isCompact
    isCompact_Icc (fun _ h => hs (subset_closure h))
  obtain ⟨K, bound⟩ := comp.exists_bound_of_continuous hc
  refine ⟨K, fixed_scale_face hf hd hs ha, fixed_space_face φ, fixed_time_face φ,
    fun t x h => mul_nonneg (hp h) (chi_nonneg (t,x)),
    (norm_nonneg (φ 0)).trans (bound 0), ?_, ?_⟩
  · intro t x h
    have le : χ (t,x) ≤ 1 :=
      (mul_le_of_le_one_right (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans
        (Real.smoothTransition.le_one _)
    rw [tensor12, abs_of_nonneg (mul_nonneg (hp h) (chi_nonneg _))]
    exact (mul_le_of_le_one_right (hp h) le).trans
      ((le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using bound h))
  · exact ((hc.measurable.comp measurable_snd.snd).mul
      (chi_smooth.continuous.measurable.comp (measurable_fst.prodMk measurable_snd.fst)))

end Unified.QuantZoom
end
#print axioms Unified.QuantZoom.fixed_zero_below
#print axioms Unified.QuantZoom.fixed_smooth
#print axioms Unified.QuantZoom.fixed_zero_two
#print axioms Unified.QuantZoom.fixed_bump_edge
#print axioms Unified.QuantZoom.fixed_scale_face
#print axioms Unified.QuantZoom.fixed_space_face
#print axioms Unified.QuantZoom.fixed_time_face
#print axioms Unified.QuantZoom.fixed_box
