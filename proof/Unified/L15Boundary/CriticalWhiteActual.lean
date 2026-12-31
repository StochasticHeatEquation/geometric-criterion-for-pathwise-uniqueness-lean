import Unified.L15Boundary.CriticalWhiteFinal

/-! Produce the physical local-survival input at every Gaussian critical
transition. The only assumption on K is the original actual-law predicate. -/
open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified
open Unified.Local17.Physical
open SHEClosed.Actual.Tight.Series
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEUnified.BoundaryFive.CriticalRange
universe v


theorem white_all_times {K : Law} (actual : actualLaw.{0} K 2 (1/2))
    (t : ℝ≥0) (ht : 0 < t) : ScalarSplit K t := by
  rcases actual with ⟨hg,_,rfl,_⟩ | ⟨j,_,eq,_⟩
  · exact CriticalWhite.gaussian_critical_scalarSplit_all hg t ht
  · exact (j.property.2.ne eq.symm).elim

theorem white_survival {K : Law} (actual : actualLaw.{0} K 2 (1/2))
    {b : ℝ} (hb : b ∈ Ioo (0:ℝ) 1) :
    localSurvival K (powerIndex 2 (1/2)) b := by
  rcases actual with ⟨hg,_,rfl,_⟩ | ⟨j,_,eq,_⟩
  · exact local_of_scalar (i := none) (by norm_num [orderedAlpha]) hg hb
      (CriticalWhite.gaussian_critical_scalarSplit_all hg _
        (Real.toNNReal_pos.mpr (sub_pos.mpr hb.2)))
  · exact (j.property.2.ne eq.symm).elim

theorem white_original :
    ∀ K, actualLaw.{0} K 2 (1/2) → localSurvival K (powerIndex 2 (1/2)) (1/1024) :=
  fun _ law => white_survival law (by constructor <;> norm_num)

end SHEUnified.BoundaryFive.CriticalRange
