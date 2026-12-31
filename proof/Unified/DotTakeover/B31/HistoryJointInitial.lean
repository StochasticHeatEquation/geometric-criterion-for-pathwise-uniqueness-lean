import Unified.DotTakeover.B31.HistoryInitial
import Unified.DotTakeover.B31.HistoryJointDensityMatch

/-! The joint path/density/noise conditional laws already constructed over
the initial subfield are concentrated on the actual measurable left-density event.
The same K, same noise, and same original initial state are retained. -/
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild SheTheorem
  SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open scoped NNReal ENNReal Topology BoundedContinuousFunction CompactlySupported
noncomputable section
namespace SHEUnified.Group11.Fibre
open SHEClosed.Actual.Limit SHEClosed.Actual.PathSpace

open SHEClosed.Actual.Tight MeasurableSpace TopologicalSpace
namespace Decode


variable {Ω : Type*} {A : MeasurableSpace Ω} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {ξ : Ω → FiniteMeasure ℝ} {γ : ℝ} {X : Paths.Process Ω}
    {v : Paths.Field Ω} {W : WhiteNoise P F} {α : Stable.Index} {D : Stable.MarkedPRM α P F}

theorem white_initial_joint (hA : A ≤ F 0) (hξ : Measurable[A] ξ)
    (h : Shift.WhiteEvolution W γ ξ X v) :
    ∃ K : Kernel (Mark.View A) (Full AllWhite), IsMarkovKernel K ∧
      HasCondDistrib (full X v (allWhite W)) (Mark.see A) K P ∧
      (∀ᵐ ω ∂P, ∀ᵐ z ∂K (Mark.see A ω), z ∈ jointLeftDensityEvent AllWhite) ∧
      ∀ᵐ ω ∂P, let ν := fibreLaw (whitePair W v) (Mark.see A) P (Mark.see A ω);
        ∃ (V : WhiteNoise (sampleLaw ν) (filtration ν)) (Y : Paths.Process (Samples ν)),
          Shift.WhiteStart V γ (fun _ => ξ ω) Y (density ν) ∧
          Identifies (sampleLaw ν) (density ν) Y ∧
          (sampleLaw ν).map (full Y (density ν) (allWhite V)) = K (Mark.see A ω) := by
  obtain ⟨K,hK,hc,hm⟩ := white_initial hA hξ h
  letI : IsMarkovKernel K := hK
  have hL : Measurable (Mark.see A) := Mark.see_meas (hA.trans (F.le _))
  have he := joint_left_density_event h.paths (white_local h) (meas_allWhite W) hL K hc
  exact ⟨K,hK,hc,ae_of_ae_map hL.aemeasurable he.2.2,hm⟩

theorem jump_initial_joint (hA : A ≤ F 0) (hξ : Measurable[A] ξ)
    (h : Shift.JumpEvolution D γ ξ X v) :
    ∃ K : Kernel (Mark.View A) (Full (AllMarks α)), IsMarkovKernel K ∧
      HasCondDistrib (full X v (allMarks D)) (Mark.see A) K P ∧
      (∀ᵐ ω ∂P, ∀ᵐ z ∂K (Mark.see A ω), z ∈ jointLeftDensityEvent (AllMarks α)) ∧
      ∀ᵐ ω ∂P, let Q := Mark.fibre D v (Mark.see A) (Mark.see A ω);
        let u := display (Prod.fst ∘ added Q);
        ∃ (E : Stable.MarkedPRM α (extended Q) (joined Q F)) (Y : Paths.Process (Extension Q)),
          E.N = D.N ∘ outcome Q ∧ (∀ C, E.count C = D.count C ∘ outcome Q) ∧
          Shift.JumpStart E γ (fun _ => ξ ω) Y u ∧ Identifies (extended Q) u Y ∧
          (extended Q).map (full Y u (allMarks E)) = K (Mark.see A ω) := by
  obtain ⟨K,hK,hc,hm⟩ := jump_initial hA hξ h
  letI : IsMarkovKernel K := hK
  have hL : Measurable (Mark.see A) := Mark.see_meas (hA.trans (F.le _))
  have he := joint_left_density_event h.paths (jump_local h) (meas_allMarks D) hL K hc
  exact ⟨K,hK,hc,ae_of_ae_map hL.aemeasurable he.2.2,hm⟩

end Decode
end SHEUnified.Group11.Fibre

#print axioms SHEUnified.Group11.Fibre.Decode.white_initial_joint
#print axioms SHEUnified.Group11.Fibre.Decode.jump_initial_joint
#check @SHEUnified.Group11.Fibre.Decode.white_initial_joint
#check @SHEUnified.Group11.Fibre.Decode.jump_initial_joint
