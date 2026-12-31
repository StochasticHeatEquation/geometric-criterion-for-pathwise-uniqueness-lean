import Unified.Theory08.Convergence
import Unified.Theory08.Boundary

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Unified.Theory08

variable {u : ℝ → ℝ}

theorem small_boundary (α : Stable.Index) (hu : ContDiffOn ℝ 2 u (Ici 0)) :
    Tendsto (boundary α.val u) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨M,hM⟩ := quadratic hu
  have hd : ContDiffOn ℝ 1 (rightD u) (Ici 0) :=
    ((contDiffOn_succ_iff_derivWithin (n := 1) (uniqueDiffOn_Ici 0)).mp hu).2.2
  obtain ⟨N,hN⟩ := exists_taylor_mean_remainder_bound (n := 0)
    (hd.mono (show Icc (0 : ℝ) 2 ⊆ Ici 0 from Icc_subset_Ici_self))
  have hs : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioo (0:ℝ) 2 :=
    Ioo_mem_nhdsGT (by norm_num)
  apply boundary_zero α (M := M) (N := N)
  · filter_upwards [hs] with x hx
    simpa using hM x ⟨hx.1.le,hx.2.le⟩
  · filter_upwards [hs] with x hx
    have he : rightD u x = deriv u x := derivWithin_of_mem_nhds (Ici_mem_nhds hx.1)
    simpa [taylor_within_zero_eval,he] using hN x ⟨hx.1.le,hx.2.le⟩

theorem zero_boundary_value (α : Stable.Index) (u : ℝ → ℝ) :
    boundary α.val u 0 = 0 := by
  have hn : 1-α.val ≠ 0 := by linarith [α.property.1]
  simp [boundary, compError, Real.zero_rpow hn]

/-- Two integrations by parts on the positive half-line. The remaining analytic
input for the transformed kernel is integrability of its weighted curvature. -/
theorem levy_ibp (α : Stable.Index) (hu : ContDiffOn ℝ 2 u (Ici 0))
    (hl : ∃ L : ℝ, ∀ x : ℝ, 1 < x → ‖compError u x‖ ≤ L*x)
    (hd : ∃ N : ℝ, ∀ᶠ x in atTop, |deriv u x - rightD u 0| ≤ N)
    (h2 : IntegrableOn (fun x : ℝ => x^(1-α.val) * deriv (deriv u) x) (Ioi 0)) :
    levy α u = (∫ x in Ioi (0:ℝ), x^(1-α.val) * deriv (deriv u) x) /
      Real.Gamma (2-α.val) := by
  have hi := stable_integrable α hu hl
  obtain ⟨L,hL⟩ := hl
  obtain ⟨N,hN⟩ := hd
  have ht := boundary_top α (M := L) (N := N)
    (by filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx; simpa using hL x hx) hN
  have hc : ContinuousWithinAt (boundary α.val u) (Ici 0) 0 := by
    rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, zero_boundary_value]
    exact small_boundary α hu
  have hr : ContDiffOn ℝ 2 u (Ioi 0) := hu.mono Ioi_subset_Ici_self
  have hr' := (contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioi).mp hr
  have hder (x : ℝ) (hx : x ∈ Ioi (0:ℝ)) :=
    boundary_deriv α.val (u := u) hx (hr'.1.differentiableAt (Ioi_mem_nhds hx))
      ((hr'.2.2.differentiableOn one_ne_zero).differentiableAt (Ioi_mem_nhds hx))
  have hg := Real.Gamma_pos_of_pos (sub_pos.mpr α.property.2)
  have he : difference α.val u = fun x =>
      Real.Gamma (2-α.val) * (compError u x * Stable.density α x) -
      x^(1-α.val) * deriv (deriv u) x := by
    funext x
    unfold difference Stable.density Stable.coefficient
    field_simp
  have hid : IntegrableOn (difference α.val u) (Ioi 0) := by
    rw [he]
    exact (hi.integrable.const_mul _).sub h2
  have hv := integral_Ioi_of_hasDerivAt_of_tendsto hc hder hid ht
  rw [zero_boundary_value, sub_zero, he, integral_sub (hi.integrable.const_mul _) h2,
    integral_const_mul] at hv
  rw [levy, eq_div_iff hg.ne', mul_comm]
  exact sub_eq_zero.mp hv

end Unified.Theory08
