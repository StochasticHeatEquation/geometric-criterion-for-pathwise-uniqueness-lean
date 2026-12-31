import SHEUnified.ZoomHitLower
import SHEUnified.ZoomHitUpper
import Unified.Theory15.WeakBoundaryBoxes

/-! Geometry bridge adapted from the historical batch04 G19Hits source.
The one-point bound uses only m = 1. -/

open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified CriticalGeometry
open scoped NNReal ENNReal Topology

noncomputable section
namespace Unified.Theory15
universe v

open Unified.Local17.Physical Unified.Theory11.SpectralCover

/-- Transfer both sides of the unit-window estimate to the geometry API.
The lower witness is also defined for an empty box. -/
theorem geometry_hit_estimates {K : Law} {α γ : ℝ} (actual : actualLaw.{v} K α γ) :
    ∃ C : ℝ, 0 < C ∧ hitEstimates (unitHit K) C := by
  obtain ⟨C, hc, hu⟩ := SHEUnified.ZoomHits.actual_upper actual
  refine ⟨C, hc, hc.le, ?_, ?_⟩
  · intro ν
    rw [ordered_unit_hit, ordered_wide]
    exact (hu ν).1
  · intro L hL
    obtain ⟨d, hd, low⟩ := Theory08.actual_unit_many_lower actual rfl
      (SHEUnified.ZoomHits.event_access actual) 1 le_rfl L hL
    refine ⟨d, hd, ?_⟩
    intro ν hν
    rw [ordered_unit_hit, HOne, ← driver_unit_many]
    exact low ν ⟨hν.2, hν.1⟩


theorem unit_hit_of_many_one {K : Law} {L : ℝ}
    (lower : ∃ δ : ℝ, 0 < δ ∧ ∀ ν ∈ lateBox L, δ ≤ (K 1 ν).real (unitMany 1)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ν, hitBox L ν → δ ≤ unitHit K ν := by
  obtain ⟨δ,hδ,low⟩ := lower
  refine ⟨δ,hδ,fun ν hν => ?_⟩
  rw [ordered_unit_hit, HOne, ← driver_unit_many]
  exact low ν ⟨hν.2,hν.1⟩

theorem many_one_of_actual {K : Law} {α γ L : ℝ}
    (actual : actualLaw.{v} K α γ) (hl : 0 < L) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ν ∈ lateBox L, δ ≤ (K 1 ν).real (unitMany 1) :=
  Theory08.actual_unit_many_lower actual rfl
    (SHEUnified.ZoomHits.event_access actual) 1 le_rfl L hl

end Unified.Theory15
end

#check @Unified.Theory15.geometry_hit_estimates
#print axioms Unified.Theory15.geometry_hit_estimates
#check @Unified.Theory15.unit_hit_of_many_one
#print axioms Unified.Theory15.unit_hit_of_many_one
#check @Unified.Theory15.many_one_of_actual
#print axioms Unified.Theory15.many_one_of_actual
