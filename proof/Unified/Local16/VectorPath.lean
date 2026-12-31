import Unified.Local16.VectorStable

/-! Banach cumulative integrals are càdlàg. The right limit retains
the current atom and the left limit omits it. -/
open MeasureTheory Set Filter Topology Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16.Vector

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : Measure Point} {f : Point → E}

theorem cumulative_on (T : ℝ≥0) (hi : IntegrableOn f (before T) N) :
    IsCadlag (fun t => ∫ p in before (min t T), f p ∂N) := by
  let M := N.restrict (before T)
  have hi' : Integrable f M := hi
  have he (t) : (∫ p in before (min t T), f p ∂N) = ∫ p, (before t).indicator f p ∂M := by
    rw [integral_indicator (before_meas _)]
    unfold M
    rw [Measure.restrict_restrict (before_meas t)]
    have hs : before t ∩ before T = before (min t T) := by ext; simp [before,le_min_iff]
    rw [hs]
  simp_rw [he]
  have hm (r) := (hi'.indicator (before_meas r)).aestronglyMeasurable
  have hb (r) : ∀ᵐ p ∂M, ‖(before r).indicator f p‖ ≤ ‖f p‖ := by
    filter_upwards with p
    by_cases h : p ∈ before r <;> simp [h]
  constructor
  · intro t
    refine tendsto_integral_filter_of_dominated_convergence _ (.of_forall hm) (.of_forall hb)
      hi'.norm ?_
    filter_upwards with p
    apply tendsto_const_nhds.congr'
    by_cases h : p.1 ≤ t
    · filter_upwards [self_mem_nhdsWithin] with r hr
      simp [before,h,h.trans (show t < r from hr).le]
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (lt_of_not_ge h))] with r hr
      simp [before,h,not_le.mpr (show r < p.1 from hr)]
  · intro t
    refine ⟨∫ p, {p : Point | p.1 < t}.indicator f p ∂M,
      tendsto_integral_filter_of_dominated_convergence _ (.of_forall hm) (.of_forall hb)
        hi'.norm ?_⟩
    filter_upwards with p
    apply tendsto_const_nhds.congr'
    by_cases h : p.1 < t
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h)] with r hr
      simp [before,h,(show p.1 < r from hr).le]
    · filter_upwards [self_mem_nhdsWithin] with r hr
      simp [before,h,not_le.mpr ((show r < t from hr).trans_le (le_of_not_gt h))]

end Unified.Local16.Vector
