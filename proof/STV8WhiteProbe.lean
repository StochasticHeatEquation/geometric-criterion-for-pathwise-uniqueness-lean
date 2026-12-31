import STV8WhiteNoise
import STV8WhiteElapsed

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

theorem shifted_probes (f : ShiftMap W ψ) (h : WalshProbe W reg γ ξ u) :
    WalshProbe W reg γ (ξ ∘ ψ) (fun t z => u t (ψ z)) := by
  intro T G
  obtain ⟨ph,lh,eq⟩ := h T G
  let a := Gaussian.integrand 1 (amplitude reg.scheme γ u) (G.potential T)
  let j := fun s z => Real.sqrt 2 * localIntegral W ph lh s z
  obtain ⟨J,hJ,hp⟩ := shifted_read f (b:=a) (I:=j) ⟨ph,lh,rfl⟩
  have he : (fun t z => a t (ψ z)) =
      Gaussian.integrand 1 (amplitude reg.scheme γ (fun t z => u t (ψ z))) (G.potential T) := by
    funext t z y
    simp only [a,Gaussian.integrand,SHEClosed.Actual.amplitude]
  rw [he] at hJ
  obtain ⟨p',l',rfl⟩ := hJ
  refine ⟨p',l',?_⟩
  filter_upwards [f.qp.ae eq,hp] with z hz hi
  have o : obsErr T G (ξ ∘ ψ) (fun t z => u t (ψ z)) z = obsErr T G ξ u (ψ z) := by
    simp only [obsErr,Mild.Source.observe,Function.comp_apply]
  exact o.trans (hz.trans (hi T))

end SHEUnified.PairFive.Separate.Absolute.L56
