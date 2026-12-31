import Unified.L15Boundary.SelectSpectrum
import Unified.DotTakeover.BoxTailOriginal

/-! Read the levelwise vague extension of the very same paper witness
as continuous data on the spaces used in the four-weight tail bound. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter SheTheorem Unified
open CriticalGeometry SHEClosed.Joint SHEClosed.Actual
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEUnified.BoundaryFive
universe v u
local notation "FM" => FiniteMeasure ℝ
local notation "Law" => Unified.Local17.Physical.Law
variable {α γ ρ η : ℝ} {K : Law} {Φ : FM → ℝ} {G : Measure ℝ → ℝ}
open Unified.Theory14
set_option maxHeartbeats 2500000

open Unified.DotTakeover.BoxTail

theorem paper_literal_extension (w : Group12.PaperWitness.{v} α γ K ρ Φ G) :
    LiteralExtension Φ := by
  obtain ⟨_,_,_,_,_,_,agree,levels,_⟩ := w
  intro L _
  let _ := SHEUnified.R5B.levelMetric L
  refine ⟨fun x => G x.val,?_,fun a => agree a.val⟩
  apply continuous_iff_seqContinuous.mpr
  intro s x hs
  exact levels L s x ((SHEUnified.R5B.vague_level_metric_equiv L s x).mp hs)

theorem paper_box_tail (w : Group12.PaperWitness.{v} α γ K ρ Φ G) :
    ∃ e : ℝ → ℝ, (∀ L, 0 ≤ e L) ∧ AntitoneOn e (Ioi 0) ∧ Tendsto e atTop (𝓝 0) ∧
      ∀ L μ, ({ν : FM | L⁻¹ ≤ Unified.Local17.Physical.moment ν 1 ∧
        Unified.Local17.Physical.moment ν 128 ≤ L}ᶜ).indicator Φ μ ≤
        e L * (heatMoment μ 128 ^ (1/4:ℝ) * (1+heatMoment μ 1)^(-8:ℝ) +
          heatMoment μ 128 ^ (1/8:ℝ) * (1+heatMoment μ 1)^(-8:ℝ) +
          heatMoment μ 128 ^ (3/4:ℝ) * (1+heatMoment μ 1)^(-8:ℝ) +
          heatMoment μ 128 ^ (1/4:ℝ) * (1+heatMoment μ 1)^(-6:ℝ)) := by
  have sp := spectrum_of_paper w
  exact box_eigenfunction_tail_expanded Φ sp.zero (fun μ => (sp.dom μ).1)
    w.2.2.2.2.1 (paper_literal_extension w)

end SHEUnified.BoundaryFive
