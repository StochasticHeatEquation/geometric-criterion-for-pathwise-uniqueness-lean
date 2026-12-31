import STV8WhiteCarry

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
set_option maxHeartbeats 620000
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

attribute [local irreducible] SheTheorem.localIntegral
variable {ψ : Ω → Ω}

theorem shifted_noise (f : ShiftMap W ψ) {b : ScalarField Ω}
    (pb : PredictableField F b) (ib : LocallySquareIntegrable P b) :
    ∀ᵐ z ∂P, ∀ r,
      localIntegral W pb ib r (ψ z) = localIntegral W (Couple.white_pred f.past pb)
        (DotCM.shift_local f.qp ib) r z := by
  have noise : ∀ B z, W.value B (ψ z) = W.value B z + ⟪ind B,(0 : PlaneL)⟫ := by
    intro B z
    simpa using f.noise B z
  filter_upwards [DotCM.local_shift W f.measurable f.qp f.past noise pb ib] with z hz r
  have h := hz r
  rw [InverseRead.no_drift,add_zero] at h
  exact h


theorem shifted_read (f : ShiftMap W ψ) {b : ScalarField Ω} {I : ℝ≥0 → Ω → ℝ}
    (e : WhiteRead45 W b I) :
    ∃ J, WhiteRead45 W (fun t z => b t (ψ z)) J ∧ ∀ᵐ z ∂P, ∀ r, I r (ψ z) = J r z := by
  obtain ⟨pb,ib,rfl⟩ := e
  let J := fun r z => Real.sqrt 2 * localIntegral W (Couple.white_pred f.past pb)
    (DotCM.shift_local f.qp ib) r z
  refine ⟨J,⟨_,_,rfl⟩,?_⟩
  filter_upwards [shifted_noise f pb ib] with z hz r
  exact congrArg (Real.sqrt 2 * ·) (hz r)

end SHEUnified.PairFive.Separate.Absolute.L56
