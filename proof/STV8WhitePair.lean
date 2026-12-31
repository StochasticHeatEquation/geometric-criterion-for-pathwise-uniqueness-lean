import STV8WhiteScalar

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
set_option maxHeartbeats 1050000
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

theorem pair_reading
    (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (v₀ : Strong.Window (.white (Shift.white W p.t)) reg γ ζ v)
    (u₀ : Strong.Window (.white (Shift.white W p.t)) reg γ ξ u)
    (start : ∀ᵐ z ∂P, ζ z = ξ z + ν z)
    (known : Measurable[F p.t] ν)
    {I J : ℝ≥0 → Ω → ℝ}
    (e : WhiteRead45 (Shift.white W p.t) (amp reg γ v) I)
    (e' : WhiteRead45 (Shift.white W p.t) (amp reg γ u) J)
    (mass : ∀ᵐ z ∂P, ∀ s, M s z = ((ν z).mass:ℝ) + (I s z - J s z)) :
    Nonempty (FreeReading W p ν M) := by
  have hν : Measurable[laterF F p.t 0] ν := by
    unfold laterF
    rwa [Shift.const,add_zero]
  obtain ⟨pc,hn,hc⟩ := channel_control reg hg hg' v₀.pred u₀.pred
  have en := pair_energy v₀ u₀ pc hc (2-p.t)
  have h := full_equation hg hg' v₀ u₀ start (2-p.t)
  obtain ⟨Y,hy⟩ := actual_states (Shift.white W p.t) pc hn hc hν h
  have fm := white_free_mass45 pc hn hc hy en.1
  refine ⟨⟨_,_,Y,_,pc,hn,hc,hy,h,en.2,?_⟩⟩
  intro s hs
  obtain ⟨A,a,ea⟩ := fm s hs
  filter_upwards [ea,sub_gap hg hg' e e' a,mass] with z hz hi hm
  rw [hm s,hi,hz]

end SHEUnified.PairFive.Separate.Absolute.L56
