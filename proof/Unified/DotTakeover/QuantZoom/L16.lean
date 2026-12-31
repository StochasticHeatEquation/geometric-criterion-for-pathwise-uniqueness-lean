import Unified.DotTakeover.QuantZoom.FromCommon
import DF5Moment
import JointTransport.KernelBox

/-! Optional leaf for the exact R7 OneWidth and R8 e,q inputs.
Requires the frozen L16 dependency modules. -/
noncomputable section
open MeasureTheory Set SheTheorem CriticalGeometry CriticalGeometry.DF5
namespace Unified.QuantZoom
open Local17.Physical (Law powerIndex)
open SHEUnified.Group12 (PaperWitness)
open scoped NNReal
universe v
variable {K : Law} {α γ ρ : ℝ} {H : FiniteMeasure ℝ → ℝ} {G : Measure ℝ → ℝ}

theorem l16_oneWidth (w : PaperWitness.{v} α γ K ρ H G) :
    OneWidth K (powerIndex α γ) ρ H := by
  obtain ⟨hr,hm,_,dom,_,_,eig,_⟩ := paper_common w
  exact ⟨hr.1,hr.2,hm,dom,fun s hs hu => eig s ⟨hs,hu⟩,paper_width w⟩

theorem l16_inputs (w : PaperWitness.{v} α γ K ρ H G) :
    JointTransport.Rigidity.Spectral K (powerIndex α γ) ρ H ∧
      (∃ A : ℝ, unitWeight K (powerIndex α γ) ρ D₀ (1/4) A) := by
  obtain ⟨hr,hm,_,dom,_,boxes,eig,_⟩ := paper_common w
  exact ⟨JointTransport.Rigidity.spectral_of_actual_witness hr hm dom boxes eig,paper_width w⟩

theorem l16_white (w : PaperWitness.{v} 2 γ K ρ H G) (hg : 1/2 ≤ γ ∧ γ < 1) :
    JointTransport.Rigidity.Spectral (Shift.whiteKernel.{v} hg) (powerIndex 2 γ) ρ H ∧
      (∃ A : ℝ, unitWeight (Shift.whiteKernel.{v} hg) (powerIndex 2 γ) ρ D₀ (1/4) A) := by
  rw [w.2.1 _ (Local17.Physical.white_actual_law.{v} hg)]
  exact l16_inputs w

theorem l16_jump {δ : Stable.Index} (w : PaperWitness.{v} δ.val γ K ρ H G)
    (hg : 1/δ.val ≤ γ ∧ γ < 1) :
    JointTransport.Rigidity.Spectral (Shift.jumpKernel.{v} (b:=δ) hg)
      (powerIndex δ.val γ) ρ H ∧
      (∃ A : ℝ, unitWeight (Shift.jumpKernel.{v} (b:=δ) hg) (powerIndex δ.val γ) ρ D₀ (1/4) A) := by
  rw [w.2.1 _ (Local17.Physical.jump_actual_law.{v} (a:=δ) hg)]
  exact l16_inputs w

theorem l16_cost (w : PaperWitness.{v} α γ K ρ H G)
    {μ : FiniteMeasure ℝ} (hm : μ ≠ 0)
    {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {X : Paths.Process Ω} {u : Paths.Field Ω} (s : Theory14.BoundarySolution P F K α γ μ X u) :
    Cost P X (powerIndex α γ) ρ D₀ :=
  fun a b ha hab => family_from_paper w hm s a b D₀ ha hab (by norm_num [D₀])

end Unified.QuantZoom
