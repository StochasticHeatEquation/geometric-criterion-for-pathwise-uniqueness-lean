import Unified.DotTakeover.NTA.Normalized
import Unified.Theory09.ScaledSlots

/-! Deterministic adapter for the two existing Theory09 heat slots.
It is downstream of the approximation. No solution or clock enters. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Unified.NTA
open Theory09

variable {h x : ℝ} {F : Field2} {G : ℕ → Kernel}

theorem smooth_uncurry {K : Kernel} (hk : SmoothSum K) :
    ContDiff ℝ ∞ (Function.uncurry K) := by
  induction hk with
  | pure u v hu hv _ _ => exact smooth_ten hu hv
  | add _ _ ih ik => exact ih.add ik

private theorem smooth_weighted {K : Kernel}
    (hk : ContDiff ℝ ∞ (Function.uncurry K)) (h x : ℝ) :
    ContDiff ℝ ∞ (weighted (heat h x) K) :=
  (smooth_ten (heat_smooth h x) (heat_smooth h x)).mul hk

private theorem slot_first {K : Kernel} (hk : ContDiff ℝ ∞ (Function.uncurry K))
    (h k x u v : ℝ) :
    slot (weightedKernel h k x K) u v =
      (h ^ (-k))^2 * D false (D false (weighted (heat h x) K)) (u,v) := by
  have hw := smooth_weighted hk h x
  rw [weighted_slot, D_x (smooth_D false hw)]
  simp_rw [D_x hw]
  rw [heat_eq]
  rfl

private theorem slot_second {K : Kernel} (hk : ContDiff ℝ ∞ (Function.uncurry K))
    (h k x u v : ℝ) :
    slot (fun y z => weightedKernel h k x K z y) u v =
      (h ^ (-k))^2 * D true (D true (weighted (heat h x) K)) (v,u) := by
  have hw := smooth_weighted hk h x
  rw [weighted_swap, weighted_slot, D_y (smooth_D true hw)]
  simp_rw [D_y hw]
  rw [heat_eq]
  change _ = (h ^ (-k))^2 * deriv (deriv (fun z =>
    MildKernel.φ h x 0 v * MildKernel.φ h x 0 z * K v z)) u
  simp_rw [mul_comm (MildKernel.φ h x 0 v)]

private theorem dd_diff (hf : ContDiff ℝ ∞ F) {K : Kernel} (hk : SmoothSum K)
    (h x : ℝ) (i j : Bool) (p : Plane) :
    D i (D j (weightedError (heat h x) K F)) p =
      D i (D j (weighted (heat h x) K)) p -
      D i (D j (weighted (heat h x) (fun u v => F (u,v)))) p := by
  have hU := smooth_weighted (smooth_uncurry hk) h x
  have hV := smooth_weighted (K := fun u v => F (u,v)) hf h x
  have eq : weightedError (heat h x) K F = fun p =>
      weighted (heat h x) K p - weighted (heat h x) (fun u v => F (u,v)) p := by
    funext p
    simp only [weightedError, weighted, mul_sub]
  rw [eq, D_sub j hU hV, D_sub i (smooth_D j hU) (smooth_D j hV)]

/-- Includes mixed partials, in addition to the pure slots below. -/
theorem Approximation.weighted_second (ha : Approximation (heat h x) F G)
    (hf : ContDiff ℝ ∞ F) (i j : Bool) (τ : Plane → Plane) :
    TendstoUniformly (fun n p => D i (D j (weighted (heat h x) (G n))) (τ p))
      (fun p => D i (D j (weighted (heat h x) (fun u v => F (u,v)))) (τ p)) atTop := by
  obtain ⟨d,hd,hb⟩ := ha.jets
  apply uniform_of_bound hd
  intro n p
  rw [← dd_diff hf (ha.sums n)]
  exact (hb n).second i j (τ p)

/-- This matches the output types of Theory09.scaled_slots for general F.
The second slot has both coordinates transposed, even for non-symmetric F. -/
theorem Approximation.heat_slots (ha : Approximation (heat h x) F G)
    (hf : ContDiff ℝ ∞ F) (k : ℝ) :
    let U := fun n => weightedKernel h k x (G n)
    let V := weightedKernel h k x (fun u v => F (u,v))
    TendstoUniformly (fun n (p : Plane) => slot (U n) p.1 p.2)
      (fun p => slot V p.1 p.2) atTop ∧
    TendstoUniformly (fun n (p : Plane) => slot (fun u v => U n v u) p.1 p.2)
      (fun p => slot (fun u v => V v u) p.1 p.2) atTop := by
  intro U V
  have hu := @Real.uniformContinuous_const_mul ((h ^ (-k))^2)
  have hg (n) := smooth_uncurry (ha.sums n)
  have hf' : ContDiff ℝ ∞ (Function.uncurry (fun u v => F (u,v))) := hf
  constructor
  · unfold U V
    simp_rw [fun n => slot_first (hg n), slot_first hf']
    exact hu.comp_tendstoUniformly (ha.weighted_second hf false false id)
  · unfold U V
    simp_rw [fun n => slot_second (hg n), slot_second hf']
    exact hu.comp_tendstoUniformly (ha.weighted_second hf true true Prod.swap)

end Unified.NTA
