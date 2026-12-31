import SHEUnified.ZoomHitEvent
import Unified.Local17.PhysicalBridge
import Unified.Theory09.OrderedPowerShortOrbit
import Unified.Theory11.OrderedWeakHit

/-! The ordered pairs live in one reference universe. Only the equality
of the entire transition family is transported. The constant precedes
the initial measure, including zero. -/
open MeasureTheory ProbabilityTheory Set Unified Unified.Local17.Physical
open scoped NNReal ENNReal

namespace SHEUnified.ZoomHits
universe v

theorem ordered_upper {i : Option Stable.Index} {γ : ℝ}
    (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ,
      HOne (orderedKernel.{v} i hg) μ ≤ C * lateV μ ∧
      H (orderedKernel.{v} i hg) 1 μ ≤ C * wide μ := by
  rw [← Theory09.ordered_kernel_universe.{v} (i := i) hg]
  obtain ⟨D,hD,one,many,_⟩ := Theory11.SpectralCover.ordered_weak_hit_upper (i := i)
    hg (Theory09.ordered_power_weak_family (i := i) hg)
  refine ⟨D + 1,add_pos_of_nonneg_of_pos hD zero_lt_one,fun μ => ?_⟩
  have grow : D * lateV μ ≤ (D + 1) * lateV μ :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (lateV_nonneg μ)
  refine ⟨(one μ).trans grow,?_⟩
  rw [← restore_V]
  exact (many μ).trans grow

theorem actual_upper {K : Law} {α γ : ℝ} (actual : actualLaw.{v} K α γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ, HOne K μ ≤ C * lateV μ ∧
      H K 1 μ ≤ C * (moment μ 128 ^ (1/4:ℝ) * (1 + moment μ 1) ^ (-8:ℝ)) := by
  rcases actual with ⟨hg,rfl,rfl,_⟩ | ⟨a,hg,rfl,rfl,_⟩
  · exact ordered_upper.{v} (i := none) hg
  · exact ordered_upper.{v} (i := some a) hg

end SHEUnified.ZoomHits
