import Unified.DotTakeover.B31.HistoryFull

/-! Direct specialization to a possibly non-countably-generated subfield
of F₀. The observation takes values in the same underlying set with the
coarser sigma field. Its comap is exactly the given initial sigma field. -/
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

theorem white_initial (hA : A ≤ F 0) (hξ : Measurable[A] ξ)
    (h : Shift.WhiteEvolution W γ ξ X v) :
    ∃ K : Kernel (Mark.View A) (Full AllWhite), IsMarkovKernel K ∧
      HasCondDistrib (full X v (allWhite W)) (Mark.see A) K P ∧
      ∀ᵐ ω ∂P, let ν := fibreLaw (whitePair W v) (Mark.see A) P (Mark.see A ω);
        ∃ (V : WhiteNoise (sampleLaw ν) (filtration ν)) (Y : Paths.Process (Samples ν)),
          Shift.WhiteStart V γ (fun _ => ξ ω) Y (density ν) ∧
          Identifies (sampleLaw ν) (density ν) Y ∧
          (sampleLaw ν).map (full Y (density ν) (allWhite V)) = K (Mark.see A ω) := by
  let x : Mark.View A → FiniteMeasure ℝ := fun ω => ξ ω
  have hx : Measurable x := fun _ hs => hξ hs
  obtain ⟨K,hK,hc,hm⟩ := white_full (F:=F) (Mark.see_meas hA) hx h
  exact ⟨K,hK,hc,ae_of_ae_map (Mark.see_meas (hA.trans (F.le _))).aemeasurable hm⟩

theorem jump_initial (hA : A ≤ F 0) (hξ : Measurable[A] ξ)
    (h : Shift.JumpEvolution D γ ξ X v) :
    ∃ K : Kernel (Mark.View A) (Full (AllMarks α)), IsMarkovKernel K ∧
      HasCondDistrib (full X v (allMarks D)) (Mark.see A) K P ∧
      ∀ᵐ ω ∂P, let Q := Mark.fibre D v (Mark.see A) (Mark.see A ω);
        let u := display (Prod.fst ∘ added Q);
        ∃ (E : Stable.MarkedPRM α (extended Q) (joined Q F)) (Y : Paths.Process (Extension Q)),
          E.N = D.N ∘ outcome Q ∧ (∀ C, E.count C = D.count C ∘ outcome Q) ∧
          Shift.JumpStart E γ (fun _ => ξ ω) Y u ∧ Identifies (extended Q) u Y ∧
          (extended Q).map (full Y u (allMarks E)) = K (Mark.see A ω) := by
  let x : Mark.View A → FiniteMeasure ℝ := fun ω => ξ ω
  have hx : Measurable x := fun _ hs => hξ hs
  obtain ⟨K,hK,hc,hm⟩ := jump_full (F:=F) (Mark.see_meas hA) hx h
  exact ⟨K,hK,hc,ae_of_ae_map (Mark.see_meas (hA.trans (F.le _))).aemeasurable hm⟩

end Decode
end SHEUnified.Group11.Fibre
