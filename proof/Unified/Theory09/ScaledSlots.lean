import Unified.Theory09.SquareLimit

open MeasureTheory Filter Set SheTheorem ProbabilityTheory
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory09

def weightedKernel (h k x : ℝ) (K : ℝ → ℝ → ℝ) (y z : ℝ) :=
  weight h k x y * weight h k x z * K y z

theorem weighted_slot (h k x : ℝ) (K : ℝ → ℝ → ℝ) (y z : ℝ) :
    slot (weightedKernel h k x K) y z = (h ^ (-k))^2 *
      deriv (deriv (fun a => MildKernel.φ h x 0 a * MildKernel.φ h x 0 z * K a z)) y := by
  have he : (fun a => weightedKernel h k x K a z) =
      (fun a => (h ^ (-k))^2 * (MildKernel.φ h x 0 a * MildKernel.φ h x 0 z * K a z)) := by
    funext a
    simp only [weightedKernel,weight,MildKernel.φ,sub_zero]
    ring
  unfold slot
  rw [he,deriv_const_mul_field',deriv_const_mul_field']

theorem weighted_swap (h k x : ℝ) (K : ℝ → ℝ → ℝ) :
    (fun y z => weightedKernel h k x K z y) =
      weightedKernel h k x (fun y z => K z y) := by
  funext y z
  rw [weightedKernel,weightedKernel,mul_comm (weight h k x z)]

theorem scaled_slots (h k x : ℝ) (K : ℕ → ℝ → ℝ → ℝ) (G : ℝ → ℝ)
    (hd : ∀ s : ℝ, s = 1 ∨ s = -1 → TendstoUniformly (fun i (p : ℝ × ℝ) =>
        deriv (deriv (fun y => MildKernel.φ h x 0 y * MildKernel.φ h x 0 p.2 *
          (if s = 1 then K i y p.2 else K i p.2 y))) p.1)
        (fun p => d2 (MildKernel.φ h x 0) (fun _ => 1) G s 1 p.1 p.2) atTop) :
    let U := fun i => weightedKernel h k x (K i)
    let V := weightedKernel h k x (fun y z => G (y-z))
    TendstoUniformly (fun i (p : ℝ × ℝ) => slot (U i) p.1 p.2)
      (fun p => slot V p.1 p.2) atTop ∧
    TendstoUniformly (fun i (p : ℝ × ℝ) => slot (fun y z => U i z y) p.1 p.2)
      (fun p => slot (fun y z => V z y) p.1 p.2) atTop := by
  intro U V
  have hu := @Real.uniformContinuous_const_mul ((h ^ (-k))^2)
  constructor
  · simp only [U,V,weighted_slot]
    simpa only [ite_true,d2,one_mul,div_one,Function.comp_def] using
      hu.comp_tendstoUniformly (hd 1 (.inl rfl))
  · simp only [U,V,weighted_swap,weighted_slot]
    simpa only [show (-1:ℝ) ≠ 1 by norm_num,ite_false,d2,one_mul,div_one,neg_one_mul,
      neg_sub,Function.comp_def] using hu.comp_tendstoUniformly (hd (-1) (.inr rfl))

theorem weighted_bound {a h : ℝ} (ha : 0 < a) (hh : a ≤ h) (k x : ℝ)
    {K : ℕ → ℝ → ℝ → ℝ} (hb : ∀ i y z, |K i y z| ≤ 1) :
    ∃ B, ∀ᶠ i in atTop, ∀ y z, |weightedKernel h k x (K i) y z| ≤ B := by
  obtain ⟨_,B,_,_,hw⟩ := weight_window ha hh |x| k
  have hw' (y) : |weight h k x y| ≤ B := by
    rw [abs_of_nonneg (weight_nonneg (ha.trans_le hh) k x _)]
    exact (hw h ⟨hh,le_rfl⟩ x le_rfl _).2
  refine ⟨B*B,.of_forall fun i y z => ?_⟩
  rw [weightedKernel,abs_mul,abs_mul]
  exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hb i y z)).trans
    (mul_le_mul (hw' y) (hw' z) (abs_nonneg _) ((abs_nonneg _).trans (hw' y)))

end Unified.Theory09
