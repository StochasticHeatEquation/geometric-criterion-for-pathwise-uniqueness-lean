import DS5R20Literal
import Unified.DotTakeover.SeparationUnifiedR29
import QZReadyR29

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified
open Unified.Local17 Unified.Local17.Physical
open SHEUnified SHEUnified.Group12 SHEUnified.SpectralV11
open scoped NNReal ENNReal
set_option maxHeartbeats 4000000
set_option maxRecDepth 9000
namespace Unified.QuantZoom.R29
universe v

theorem at_record_dual (dual : L29Shape.DualStatement) : Original.{v} := by
  intro α j ha hu hj ht k
  have hp := zero_lt_one.trans ha
  have hg : 1/α ≤ j/α ∧ j/α < 1 :=
    ⟨div_le_div_of_nonneg_right hj hp.le,(div_lt_one hp).2 (by linarith)⟩
  obtain ⟨K,r,H,E,a,uniq,sol,bounds,access,sm⟩ := SpectralV11.original.{v} ⟨ha,hu⟩ hg
  have w := witness_from_spectrum a uniq sol bounds
  have e : powerIndex α (j/α) = k := by
    rw [powerIndex,mul_div_cancel₀ j hp.ne']
  rw [e] at bounds access sm
  exact ⟨K,r,H,E,a,uniq,sol,bounds,access,sm,w,fun _ hm => zoom_from_paper w hm,
    quantitative_return_shape_at_witness ha hu hj ht
      (L29Shape.certificate_shape dual ha hu hj ht) w⟩

end Unified.QuantZoom.R29

namespace SHEUnified.OriginalSeparation
open BoundaryFive
universe u v

theorem physical_of_dual (dual : L29Shape.DualStatement) : PhysicalDetectionR29.{0} := by
  constructor
  · intro γ hg σ Φ G hw h
    let w : Selected 2 γ := ⟨orderedKernel.{0} none hg, σ, Φ, G, hw⟩
    have ret := (Selected.conclusions.{0} w ⟨by norm_num,le_rfl⟩ hg).returns
    exact DS5.RealRows.Front.Actual.detect_literal_dual none hg ret h (fun _ => dual)
  · intro a γ hg σ Φ G hw h
    let w : Selected a.val γ := ⟨orderedKernel.{0} (some a) hg, σ, Φ, G, hw⟩
    have ret := (Selected.conclusions.{0} w ⟨a.property.1,a.property.2.le⟩ hg).returns
    exact DS5.RealRows.Front.Actual.detect_literal_dual (some a) hg ret h (fun _ => dual)

theorem detection_of_dual (dual : L29Shape.DualStatement) : DetectionV8.{u,0} :=
  detection_branches_r29.mpr (physical_of_dual dual)

theorem conclusions_of_dual (dual : L29Shape.DualStatement) :
    SeparationV8.{u,v} ∧ UnifiedV8.{u} :=
  originals_of_branches_r29 (physical_of_dual dual)

end SHEUnified.OriginalSeparation

