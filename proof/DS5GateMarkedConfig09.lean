import DS5GateMarkedRestore09
import DS5Natural
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open Unified.Local16 Unified.Local16.Strong
open Unified.Local17.Zoom
open Unified.Local17.Physical (powerIndex focus)
open G23.JointLaw (MarkedData MarkedLaw)
open Unified.Stable
open Group17.StableArray (fullArray futureArray)
open Group17.StableArray (startQ stopQ)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open DS5.Accepted (marked_reg)
open scoped NNReal ENNReal Unified.Conv Topology
namespace DS5.Gate09
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
set_option maxHeartbeats 3300000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] {γ ξ h : ℝ} {r : ℝ≥0} {i : Stable.Index}
    {u : Paths.Field Ω} {X : Paths.Process Ω} {μ : State} {ρ : Measure MarkedData} {K : Laws MarkedData}
    [IsMarkovKernel K] {f : Reader MarkedData} {g : Ω → State}

open Unified.Gaussian Unified.Mild SHEG14.SignedMild
open DS5
open DS5.Moments (markBox spaceBox timeBox amp amp_eq amp_bounds)
open DS5.Box (branch output)
open DS5.Edited (Change Past step impulse test regular_test)
open DS5.First (loc site old present τ)
open scoped Classical
variable {D : MarkedPRM i P F} {A : Set ℝ} {ε : ℝ} {θ : Ω → Ω}
    {C : Set Ω} {τ' : Ω → ℝ≥0}
open DS5.Edited (Canonical counts causal_usual past_from_counts)
theorem physical_change_full (D : MarkedPRM i P F) (s : ℝ≥0) (hr : 0 < r) (x : ℝ)
    (he : 0 < ε) (sh : PhysicalChange D s hr x ε θ)
    (fix : ∀ᵐ z ∂P, z ∉ branch (normalizedMarks D s hr x) ε → θ z = z) :
    let J := normalizedMarks D s hr x
    let V := markBox i ε
    Change D θ (branch J ε) (markTime D s hr x ε)
      (fun z => x+Real.sqrt r*loc J V z)
      (fun z => Jump.markUnit i r*old J V z)
      (fun z => Jump.markUnit i r*output J ε z) := by
  intro J V
  filter_upwards [sh,change_of_physical D s hr x he sh fix,fix] with z hz h e
  refine ⟨?_,?_⟩
  · intro hn
    rw [e hn]
  intro hc
  obtain ⟨ht,hz₀,hb,_⟩ := h.2 hc
  exact ⟨add_pos_of_nonneg_of_pos bot_le (mul_pos hr ht),mul_pos (unit_pos i hr) hz₀,
    mul_lt_mul_of_pos_left hb (unit_pos i hr),hz hc⟩

theorem canonical_raise (D : MarkedPRM i P F) (s : ℝ≥0) (hr : 0 < r) (x : ℝ)
    (he : 0 < ε) (hf : Canonical D) (sh : PhysicalChange D s hr x ε θ)
    (fix : ∀ᵐ z ∂P, z ∉ branch (normalizedMarks D s hr x) ε → θ z = z)
    (mp : QuasiMeasurePreserving θ P P) (ca : ∀ t, Measurable[counts D t,counts D t] θ) :
    Raise (normalizedMarks D s hr x) ε θ :=
  raise_of_physical D s hr x he sh fix mp (causal_usual hf mp ca)
    (past_from_counts hf mp (physical_change_full D s hr x he sh fix))

theorem config_raise (i : Stable.Index) (s : ℝ≥0) (hr : 0 < r) (x : ℝ)
    {T : Config.Input → Config.Input} (he : 0 < ε) (hm : Measurable T)
    (ac : (Config.law i).map T ≪ Config.law i)
    (ca : ∀ t, Measurable[Config.rawCounts t,Config.rawCounts t] T)
    (sh : PhysicalChange (Config.driver i) s hr x ε (Config.lift i T))
    (fix : ∀ᵐ z ∂Config.probLaw i,
       z ∉ branch (normalizedMarks (Config.driver i) s hr x) ε → Config.lift i T z = z) :
    Raise (normalizedMarks (Config.driver i) s hr x) ε (Config.lift i T) :=
  canonical_raise _ s hr x he (Config.canonical i) sh fix
    ⟨(Config.lift_meas hm ac).aemeasurable,Config.lift_ac hm ac⟩ (Config.lift_causal i ca)

#print axioms physical_change_full
#print axioms canonical_raise
#print axioms config_raise
end DS5.Gate09
