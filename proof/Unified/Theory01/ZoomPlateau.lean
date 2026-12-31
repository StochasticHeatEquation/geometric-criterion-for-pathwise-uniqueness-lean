import Unified.Theory01.ZoomRatio

open MeasureTheory Set Filter Topology SheTheorem Unified.Gaussian
open scoped ENNReal
noncomputable section
namespace Unified.Theory01

namespace Background

/-- The proof needs no derivative bounds on the plateau. -/
structure Cut (R : ℝ) (χ : ℝ → ℝ) : Prop where
  meas : Measurable χ
  range : ∀ x, χ x ∈ Icc (0:ℝ) 1
  one : ∀ x ∈ Icc (-R) R, χ x = 1

theorem measurable_cut (R : ℝ) :
    Cut R ((Icc (-R) R).indicator fun _ => (1:ℝ)) := by
  refine ⟨measurable_const.indicator measurableSet_Icc,fun x => ?_,fun x hx => indicator_of_mem hx _⟩
  by_cases hx : x ∈ Icc (-R) R <;> simp [hx]

def weight (η : ℝ) (χ : ℝ → ℝ) (x : ℝ) := 1 - (1-η)*χ x

theorem weight_bounds {R η : ℝ} {χ : ℝ → ℝ} (he : η ∈ Ioo (0:ℝ) 1)
    (hc : Cut R χ) (x : ℝ) : weight η χ x ∈ Icc η 1 := by
  have h := sub_nonneg.mpr he.2.le
  unfold weight
  exact ⟨by linarith [mul_le_of_le_one_right h (hc.range x).2],
    sub_le_self _ (mul_nonneg h (hc.range x).1)⟩

variable {ι : Type*} [Finite ι] {b : ℝ} {f : ι → ℝ → ℝ} {δ : ι → ℝ}

/-- First choose a common radius, then take any sufficiently small positive
floor. Neither parameter depends on the measure or the shape of the cutoff. -/
theorem domination (hb : 0 < b) (hu : b < 1/16) (hf : ∀ i, ZoomPhysical b (f i))
    (hd : ∀ i, 0 < δ i) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ η in 𝓝[>] (0:ℝ), η < 1 ∧
      ∀ χ : ℝ → ℝ, Cut R χ → ∀ i x,
        weight η χ x * |f i x| ≤ δ i * heatKernel 32 x := by
  let g := fun i x => |f i x| / heatKernel 32 x
  have hp : ∀ x, 0 < heatKernel 32 x := heatKernel_pos (by norm_num)
  have tail : ∀ᶠ x in cocompact ℝ, ∀ i, g i x < δ i :=
    eventually_all.mpr fun i => ((hf i).ratio hb hu).2.eventually (gt_mem_nhds (hd i))
  obtain ⟨r,hr⟩ := Metric.closedBall_compl_subset_of_mem_cocompact tail 0
  let R := max r 1
  have small : ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ i, ∀ x ∈ Icc (-R) R, η * g i x ≤ δ i := by
    refine eventually_all.mpr fun i => ?_
    have c : Continuous (g i) :=
      ((hf i).ratio hb hu).1.abs.div (continuous_heatKernel (by norm_num)) (fun x => (hp x).ne')
    obtain ⟨C,hC⟩ := (show IsCompact (Icc (-R) R) from isCompact_Icc).bddAbove_image c.continuousOn
    have l : Tendsto (fun η : ℝ => η*C) (𝓝[>] 0) (𝓝 0) := by
      have u : Tendsto (fun η : ℝ => η) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa only [zero_mul] using u.mul_const C
    filter_upwards [self_mem_nhdsWithin,l.eventually (gt_mem_nhds (hd i))] with η he hl
    exact fun x hx => (mul_le_mul_of_nonneg_left (hC (mem_image_of_mem _ hx))
      (show 0 < η from he).le).trans hl.le
  refine ⟨R, lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩
  filter_upwards [small,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds
    (show (0:ℝ) < 1 by norm_num))] with η hs he hl
  refine ⟨hl,fun χ hc i x => ?_⟩
  by_cases hx : x ∈ Icc (-R) R
  · have e : weight η χ x = η := by rw [weight,hc.one x hx]; ring
    rw [e]
    apply (div_le_iff₀ (hp x)).mp
    rw [mul_div_assoc]
    exact hs i x hx
  have out : x ∈ (Metric.closedBall (0:ℝ) r)ᶜ := by
    intro hm
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hm
    exact hx (abs_le.mp (hm.trans (le_max_left _ _)))
  exact (mul_le_of_le_one_left (abs_nonneg _) (weight_bounds ⟨he,hl⟩ hc x).2).trans
    ((div_le_iff₀ (hp x)).mp (hr out i).le)

end Background
end Unified.Theory01
