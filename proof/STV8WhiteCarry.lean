import STV8WhitePull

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
set_option maxHeartbeats 490000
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

variable {ψ : Ω → Ω}

theorem shifted_readable (f : ShiftMap W ψ) (a : Readable P F ξ u) :
    Readable P F (ξ ∘ ψ) (fun t z => u t (ψ z)) := by
  refine ⟨a.past.comp (f.past 0),?_,?_,fun T => f.qp.ae (a.localOne T)⟩
  · have hu : PredictableField F (fun t z y => (u t z y:ℝ)) := a.pred.coe_nnreal_real
    have hv := Couple.white_pred f.past hu
    change @Measurable _ _ (F.predictable.prod inferInstance) _ (fun q : (ℝ≥0 × Ω) × ℝ => u q.1.1 (ψ q.1.2) q.2)
    simpa only [Real.toNNReal_coe] using Measurable.real_toNNReal hv
  intro T
  let g := fun z => eLpNorm (realField u z) 2 (Clock.spaceTime T)
  have mg : Measurable g := by
    unfold g
    simp_rw [norm_two a.pred]
    exact ((accrued_past a.pred 2 T).mono (F.le T) le_rfl).pow_const _
  obtain ⟨B,pr⟩ := f.price
  change (∫⁻ z, g (ψ z) ∂P) ≠ ∞
  rw [← lintegral_map mg f.measurable]
  apply ne_top_of_le_ne_top _ (lintegral_mono' pr (le_refl g))
  rw [lintegral_smul_measure]
  exact ENNReal.mul_ne_top ENNReal.coe_ne_top (a.finite T)

end SHEUnified.PairFive.Separate.Absolute.L56
