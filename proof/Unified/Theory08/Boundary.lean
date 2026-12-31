import Unified.Theory08.Scale
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Unified.Theory08

/-- Boundary terms for two integrations by parts, before division by Γ(2-α). -/
def boundary (α : ℝ) (u : ℝ → ℝ) (x : ℝ) :=
  -(α-1) * x^(-α) * compError u x - x^(1-α) * (deriv u x - rightD u 0)

def difference (α : ℝ) (u : ℝ → ℝ) (x : ℝ) :=
  α*(α-1) * x^(-1-α) * compError u x - x^(1-α) * deriv (deriv u) x

theorem boundary_deriv (α : ℝ) {u : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hu : DifferentiableAt ℝ u x) (hdu : DifferentiableAt ℝ (deriv u) x) :
    HasDerivAt (boundary α u) (difference α u x) x := by
  have dr : HasDerivAt (compError u) (deriv u x - rightD u 0) x := by
    unfold compError
    simpa [Pi.sub_def] using
      (hu.hasDerivAt.sub_const (u 0)).sub ((hasDerivAt_id' x).mul_const (rightD u 0))
  have h1 := (Real.hasDerivAt_rpow_const (p := -α) (Or.inl hx.ne')).const_mul (-(α-1))
  have h2 := Real.hasDerivAt_rpow_const (p := 1-α) (Or.inl hx.ne')
  convert (h1.mul dr).sub (h2.mul (hdu.hasDerivAt.sub_const (rightD u 0))) using 1
  all_goals first | rfl | (unfold difference; rw [show -α-1 = -1-α by ring, show 1-α-1 = -α by ring]; ring)

theorem truncated_ibp (α : ℝ) {u : ℝ → ℝ} {l r : ℝ} (hl : 0 < l) (hr : 0 < r)
    (hu : DifferentiableOn ℝ u (Ioi 0)) (hdu : DifferentiableOn ℝ (deriv u) (Ioi 0))
    (h2 : ContinuousOn (deriv (deriv u)) (Ioi 0)) :
    (∫ x in l..r, difference α u x) = boundary α u r - boundary α u l := by
  have hs : uIcc l r ⊆ Ioi (0:ℝ) := fun _ hx => lt_of_lt_of_le (lt_min hl hr) hx.1
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x hx
    exact boundary_deriv α (hs hx) (hu.differentiableAt (Ioi_mem_nhds (hs hx)))
      (hdu.differentiableAt (Ioi_mem_nhds (hs hx)))
  · apply ContinuousOn.intervalIntegrable
    have hu' := hu.continuousOn.mono hs
    have h2' := h2.mono hs
    have hp (p : ℝ) : ContinuousOn (fun x : ℝ => x^p) (uIcc l r) :=
      continuousOn_id.rpow_const (fun x hx => Or.inl (ne_of_gt (hs hx)))
    unfold difference compError
    exact ((continuousOn_const.mul (hp _)).mul ((hu'.sub continuousOn_const).sub
      (continuousOn_id.mul continuousOn_const))).sub ((hp _).mul h2')

/-- One estimate handles the two ends: q=1 gives 2-α at the origin,
q=0 gives 1-α at infinity. -/
theorem boundary_limit {α q M N : ℝ} {u : ℝ → ℝ} {l : Filter ℝ}
    (hx : ∀ᶠ x in l, 0 < x)
    (hR : ∀ᶠ x in l, |compError u x| ≤ M * x^(q+1))
    (hD : ∀ᶠ x in l, |deriv u x - rightD u 0| ≤ N * x^q)
    (ht : Tendsto (fun x : ℝ => x^(1-α+q)) l (𝓝 0)) :
    Tendsto (boundary α u) l (𝓝 0) := by
  have hlim := ht.const_mul (|-(α-1)| * M+N)
  rw [mul_zero] at hlim
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hx,hR,hD] with x hp hr hd
  simp only [Real.norm_eq_abs, boundary]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hp (-α)),
    abs_of_pos (Real.rpow_pos_of_pos hp (1-α))]
  refine (add_le_add (mul_le_mul_of_nonneg_left hr (by positivity))
    (mul_le_mul_of_nonneg_left hd (by positivity))).trans_eq ?_
  have he : x^(-α) * x^(q+1) = x^(1-α+q) := by
    rw [← Real.rpow_add hp, show -α + (q+1) = 1-α+q by ring]
  have he' := Real.rpow_add hp (1-α) q
  calc
    _ = |-(α-1)| * M * (x^(-α) * x^(q+1)) + N * (x^(1-α)*x^q) := by ring
    _ = _ := by rw [he, ← he', add_mul]

theorem boundary_zero (α : Stable.Index) {u : ℝ → ℝ} {M N : ℝ}
    (hR : ∀ᶠ x in 𝓝[>] (0:ℝ), |compError u x| ≤ M*x^2)
    (hD : ∀ᶠ x in 𝓝[>] (0:ℝ), |deriv u x - rightD u 0| ≤ N*x) :
    Tendsto (boundary α.val u) (𝓝[>] 0) (𝓝 0) := by
  have hp : 0 < 1-α.val+1 := by linarith [α.property.2]
  apply boundary_limit (q := 1) (M := M) (N := N) (l := 𝓝[>] (0:ℝ)) (by exact self_mem_nhdsWithin)
  · simpa [Real.rpow_two, show (1:ℝ)+1 = 2 by norm_num] using hR
  · simpa using hD
  · have h : ContinuousAt (fun x : ℝ => x^(1-α.val+1)) 0 :=
      continuousAt_id.rpow_const (Or.inr hp.le)
    simpa [Real.zero_rpow hp.ne'] using h.continuousWithinAt (s := Ioi 0) |>.tendsto

theorem boundary_top (α : Stable.Index) {u : ℝ → ℝ} {M N : ℝ}
    (hR : ∀ᶠ x in atTop, |compError u x| ≤ M*x)
    (hD : ∀ᶠ x in atTop, |deriv u x - rightD u 0| ≤ N) :
    Tendsto (boundary α.val u) atTop (𝓝 0) := by
  apply boundary_limit (q := 0) (M := M) (N := N) (eventually_gt_atTop 0)
  · simpa using hR
  · simpa using hD
  · rw [show 1-α.val+0 = -(α.val-1) by ring]
    exact tendsto_rpow_neg_atTop (sub_pos.mpr α.property.1)

end Unified.Theory08
