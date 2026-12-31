import DS5GateS25Trial09
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Unified.Local16 Unified.Local16.Strong
open Unified.Local17.Physical (powerIndex focus)
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open SHEUnified.PairFive (labels)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open DS5.Grid DS5.RealRows
open RectangleScreen (Label t x)
open Unified.DotTakeover.Zoom (flag)
open scoped NNReal ENNReal ProbabilityTheory Classical
namespace DS5.Gate09
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 250000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
universe u w v
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {q Q H a β K A D L B k b c C h R p₀ B₀ γ : ℝ}
    {U : Paths.Process Ω} {N : ℕ} {μ : State} {v₀ : Label h → Ω → ℝ}
open DS5.Config (Sample probLaw driver)
open Group17.StableArray (futureArray)
open DS5.Cut (StartReading)
open Unified.Theory07.Killing (s)

theorem stable_active {ε : ℝ} (i : Stable.Index) (hh : 0 < h) (hs : h ≤ 1) (he : 0 < ε)
    (p : Trial (probLaw i) (Config.F i) Q H a K A h)
    {S : Set (Sample i)} (me : MeasurableSet[Config.F i p.t] S)
    (sel : ∀ᵐ z ∂probLaw i, z ∈ S → (Push.upper i p.t p.x ε h he hh).transform z ≠ z) :
    let b := Push.upper i p.t p.x ε h he hh
    MeasurableSet[Config.F i p.t] (S ∩ b.active) ∧
      (∀ᵐ z ∂probLaw i, z ∈ S ∩ b.active ↔ z ∈ S) ∧
      (condExp (Config.F i (p.t-h.toNNReal)) (probLaw i) (flag (S ∩ b.active))) =ᵐ[probLaw i]
      (condExp (Config.F i (p.t-h.toNNReal)) (probLaw i) (flag S)) := by
  intro b
  have ht : h.toNNReal ≤ p.t := Real.toNNReal_le_iff_le_coe.mpr (by linarith [p.tx.1])
  have before : ∀ q ∈ (Push.cell i p.t p.x ε h hh).carrier, q.1 ≤ p.t := by
    intro q hq
    have hx : (q.1:ℝ) ≤ p.t-h+h/2 := hq.1.2
    exact NNReal.coe_le_coe.mp (by linarith)
  have hm : ∀ᵐ z ∂probLaw i, z ∈ S ∩ b.active ↔ z ∈ S := by
    filter_upwards [sel,physical_active i ht hh p.x he,(actual_raise i ht hh p.x he).fixed]
      with z hz ha hf
    exact ⟨fun hz => hz.1,fun hs => ⟨hs,ha.mpr (by
      by_contra hn
      exact hz hs (hf hn))⟩⟩
  refine ⟨me.inter (b.active_meas before),hm,condExp_congr_ae ?_⟩
  filter_upwards [hm] with z hz
  unfold flag
  simp only [indicator,hz]

#print axioms stable_active
end DS5.Gate09
