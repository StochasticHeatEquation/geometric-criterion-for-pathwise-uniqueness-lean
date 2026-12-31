import Group12.Auxiliary
import Group12Main.ActualWide

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open scoped Topology ENNReal NNReal
open Unified.Local17 Unified.Local17.Physical
namespace SHEUnified.Group12
universe v

theorem actual_one_step_family {K : Law} {α γ : ℝ}
    (actual : actualLaw.{v} K α γ) (D : ℝ) (hd : 128 ≤ D) :
    one_step_family K (powerIndex α γ) D := by
  obtain ⟨s,C,M,hs,hc,hm,bounds⟩ := Drift.actual_family actual hd
  refine ⟨s,C,M,hs,hc,hm,?_⟩
  intro l hl m h
  exact bounds l hl m ⟨h.1,by linarith [h.2]⟩

end SHEUnified.Group12
end

#check SHEUnified.Group12.actual_one_step_family
#print axioms SHEUnified.Group12.actual_one_step_family
