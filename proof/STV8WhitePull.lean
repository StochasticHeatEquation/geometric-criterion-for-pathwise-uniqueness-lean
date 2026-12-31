import STV8WhiteReading

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace ProbabilityTheory
open Unified Unified.Theory10 Unified.Theory10.Window
open SHEUnified.R2 Unified.Theory07.Killing Unified.DotTakeover Unified.DotTakeover.L44
open Unified.Conv Unified.Couple.Lip Unified.Group16Stop Unified.LinearInputs16
open Unified.Theory11.BandClosure Unified.Theory11.White43
open OrderChain OrderChain.StabilityB
open Unified.Local16.Strong
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open DS5.RealRows
open scoped Unified.Conv
namespace SHEUnified.PairFive.Separate.Absolute.L56
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
set_option maxHeartbeats 430000
set_option synthInstance.maxSize 820
universe u
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] {W : WhiteNoise P F}
    {θ η : Ω → Ω} {D : Set Ω} {q H a K A h k d p₀ : ℝ} {J : ℕ} {L₀ : ℝ≥0}
    {p : Trial P F q H a K A h} {δ ν : Ω → FiniteMeasure ℝ} {X : Paths.Process Ω}
    {E : Type} [MeasurableSpace E] {N : ℝ≥0 → Ω → E} {M : ℝ≥0 → Ω → ℝ}


open Unified.Theory11.Merge43
variable {T r : ℝ≥0} {c w : ScalarField Ω} {L : ℝ} 

open Unified.Local16 Unified.Local16.ClockRoot
open SHEClosed.Actual (amplitude amplitude_pred)
open SHEClosed.Actual.Tight (PlaneL ind)
open SHEClosed.Actual.Tight.Series (WhitePath)
variable {γ : ℝ} {μ : State} {reg : Fixed 2} {u v : Paths.Field Ω} {ξ ζ : Ω → State} {l : ℝ≥0}

open scoped Classical

/-- Only the upper start on the selected cut is edited. -/
def raise (D : Set Ω) (θ : Ω → Ω) := D.piecewise θ id

structure ShiftMap (W : WhiteNoise P F) (ψ : Ω → Ω) : Prop where
  measurable : Measurable ψ
  qp : QuasiMeasurePreserving ψ P P
  past : ∀ r, @Measurable _ _ (F r) (F r) ψ
  price : ∃ B : ℝ≥0, P.map ψ ≤ (B:ℝ≥0∞) • P
  noise : ∀ B z, W.value B (ψ z) = W.value B z

theorem shifted (e : Canonical.Early p D X N θ η δ k d p₀ L₀)
    (i : InverseRead W p.t θ η) :
    ShiftMap (Shift.white W p.t) (raise D θ) := by
  have md := e.swap.forward.cut
  have hD := F.le _ _ md
  have mm : Measurable (raise D θ) := Measurable.piecewise hD i.forward measurable_id
  have sub : P.map (raise D θ) ≤ (P.restrict D).map θ + P := by
    have h1 : (P.restrict D).map (raise D θ) = (P.restrict D).map θ := by
      apply Measure.map_congr
      filter_upwards [ae_restrict_mem hD] with z hz
      exact piecewise_eq_of_mem D θ id hz
    have h2 : (P.restrict Dᶜ).map (raise D θ) = P.restrict Dᶜ := by
      nth_rw 2 [← Measure.map_id (μ:=P.restrict Dᶜ)]
      apply Measure.map_congr
      filter_upwards [ae_restrict_mem hD.compl] with z hz
      exact piecewise_eq_of_notMem D θ id hz
    rw [← Measure.restrict_add_restrict_compl (μ:=P) hD,Measure.map_add _ _ mm,
      Measure.restrict_add_restrict_compl hD,h1,h2]
    exact add_le_add le_rfl Measure.restrict_le_self
  obtain ⟨B,b⟩ := e.swap.forward.move.dom
  have pr : P.map (raise D θ) ≤ (↑(B+1:ℝ≥0):ℝ≥0∞) • P := by
    rw [ENNReal.coe_add,ENNReal.coe_one,add_smul,one_smul]
    exact le_trans sub (add_le_add b le_rfl)
  refine ⟨mm,⟨mm.aemeasurable,?_⟩,?_,⟨_,pr⟩,?_⟩
  · intro A ha
    exact le_bot_iff.mp ((pr A).trans (by simp [ha]))
  · intro t
    rw [Shift.const]
    exact Measurable.piecewise (F.mono le_self_add _ md) (i.past _) measurable_id
  intro B z
  by_cases h : z ∈ D
  · have r := i.future B (θ z)
    rw [i.left z] at r
    simpa [raise,h] using r.symm
  simp [raise,h]

end SHEUnified.PairFive.Separate.Absolute.L56
