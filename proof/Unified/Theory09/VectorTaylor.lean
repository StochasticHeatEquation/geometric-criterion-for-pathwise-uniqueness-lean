import Unified.Theory09.MovingJump

open MeasureTheory Filter Set Unified.Stable
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory09
open ProbabilityTheory

variable {ι : Type*} [Fintype ι] {φ : (ι → ℝ) → ℝ} {B : ℝ}

/-- The finite product carries the sup norm. No bound on the test itself. -/
structure BoundedDerivatives (φ : (ι → ℝ) → ℝ) (B : ℝ) : Prop where
  smooth : ContDiff ℝ 2 φ
  first : ∀ x, ‖fderiv ℝ φ x‖ ≤ B
  second : ∀ x, ‖fderiv ℝ (fderiv ℝ φ) x‖ ≤ B

def vectorError (φ : (ι → ℝ) → ℝ) (y z : ι → ℝ) :=
  φ (y + z) - φ y - fderiv ℝ φ y z

theorem vectorError_cont (h : BoundedDerivatives φ B) :
    Continuous (Function.uncurry (vectorError φ)) := by
  have hc := h.smooth.continuous
  have hd := h.smooth.continuous_fderiv (by norm_num)
  unfold Function.uncurry vectorError
  exact ((hc.comp (continuous_fst.add continuous_snd)).sub (hc.comp continuous_fst)).sub
    ((hd.comp continuous_fst).clm_apply continuous_snd)

theorem vectorError_bound (h : BoundedDerivatives φ B) (y z : ι → ℝ) :
    ‖vectorError φ y z‖ ≤ (2*B) * (Stable.cost ‖z‖).toReal := by
  let D := fderiv ℝ φ
  have hB := (norm_nonneg _).trans (h.first y)
  have hD : ContDiff ℝ 1 D := h.smooth.fderiv_right (by norm_num)
  have hl (x : ι → ℝ) : ‖D x - D y‖ ≤ B * ‖x-y‖ :=
    (convex_univ : Convex ℝ (univ : Set (ι → ℝ))).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => hD.differentiable (by norm_num) x) (fun x _ => h.second x)
        (mem_univ _) (mem_univ _)
  have step (C : ℝ) (hb : ∀ x ∈ Metric.closedBall y ‖z‖, ‖D x - D y‖ ≤ C) :
      ‖vectorError φ y z‖ ≤ C * ‖z‖ := by
    let G := fun x => φ x - D y x
    have hg (x) : HasFDerivAt G (D x - D y) x :=
      ((h.smooth.differentiable (by norm_num) x).hasFDerivAt).sub (D y).hasFDerivAt
    have hs : y + z ∈ Metric.closedBall y ‖z‖ := by simp [Metric.mem_closedBall,dist_eq_norm]
    have he := (convex_closedBall y ‖z‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun x _ => (hg x).hasFDerivWithinAt) hb (Metric.mem_closedBall_self (norm_nonneg _)) hs
    rw [add_sub_cancel_left] at he
    have eq : vectorError φ y z = G (y + z) - G y := by
      unfold G vectorError D
      rw [map_add]
      ring
    rwa [eq]
  rcases min_choice (‖(‖z‖ : ℝ)‖ₑ ^ 2) ‖(‖z‖ : ℝ)‖ₑ with he|he
  · rw [Stable.cost,he,ENNReal.toReal_pow,toReal_eNorm,norm_norm,sq,← mul_assoc]
    apply step
    intro x hx
    rw [Metric.mem_closedBall,dist_eq_norm] at hx
    exact (hl x).trans (mul_le_mul (by linarith) hx (norm_nonneg _) (by positivity))
  · rw [Stable.cost,he,toReal_eNorm,norm_norm]
    exact step _ fun x _ => (norm_sub_le ..).trans
      (by rw [two_mul]; exact add_le_add (h.first x) (h.first y))

theorem vector_cost_sum (z : ι → ℝ) :
    Stable.cost ‖z‖ ≤ ∑ i, Stable.cost (z i) := by
  classical
  rcases isEmpty_or_nonempty ι with h|h
  · have hz : z = 0 := funext fun i => isEmptyElim i
    simp [hz]
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image Finset.univ (fun i => |z i|) Finset.univ_nonempty
  have he : ‖z‖ ≤ |z i| := (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr
    fun j => (Real.norm_eq_abs _).le.trans (hmax j (Finset.mem_univ j))
  rw [← abs_of_nonneg (norm_nonneg z)] at he
  exact (Laplace.cost_mon he).trans (Finset.single_le_sum (f := fun k => Stable.cost (z k)) (fun _ _ => zero_le) hi)

end Unified.Theory09
