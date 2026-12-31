import DS5R21Literal
import Unified.DotTakeover.SeparationUnifiedR29

/-! Use the physical return estimate of the given spectral witness.
L17 supplies the realized law at that same exponent in both branches. -/
namespace SHEUnified.OriginalSeparation
universe w v
set_option maxHeartbeats 1200000

theorem physical_detection_original : PhysicalDetectionR29.{0} := by
  constructor
  · intro γ hg ρ Φ G q hr
    have ret : BoundaryFive.SomeReturn.{0} 2 γ ρ :=
      (BoundaryFive.physical_boundary_conclusions.{0,0} ⟨one_lt_two, le_rfl⟩ hg q).returns
    exact DS5.RealRows.Front.Actual.detection_original (γ := γ) (τ := ρ) none hg ret hr
  · intro a γ hg ρ Φ G q hr
    have ret : BoundaryFive.SomeReturn.{0} a.val γ ρ :=
      (BoundaryFive.physical_boundary_conclusions.{0,0}
        ⟨a.property.1, a.property.2.le⟩ hg q).returns
    exact DS5.RealRows.Front.Actual.detection_original (γ := γ) (τ := ρ) (some a) hg ret hr

theorem detection_v8_original : DetectionV8.{w,0} :=
  detection_branches_r29.mpr physical_detection_original

theorem separation_original : SeparationV8.{w,v} :=
  separation_r29 detection_v8_original.{w}

theorem unified_original : UnifiedV8.{w} :=
  unified_of_separation_r29 separation_original.{w,w}

end SHEUnified.OriginalSeparation
