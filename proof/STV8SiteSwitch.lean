import STV8SiteEquation
import DS5R16Cell

/-! Both directions of the R16 mark exchange preserve the unnormalised
cut law and preserve adaptedness throughout the filtration. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Unified.Local16.Strong Unified.Theory07.Killing
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open SHEUnified.Group19.Killed (Right FixedPull)
open DS5.Success.V8 (pullMass transported_edits)
open Group06.Disjoint
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.RealRows.Sign
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 220000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
universe u
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {H a A h K q k b ε : ℝ} {J : ℕ}
    {t r v : ℝ≥0} {S D : Set Ω} {θ η : Ω → Ω} {Z : ℝ≥0 → Ω → ℝ}
open DS5.Config (Sample probLaw driver)
open DS5.Push (upper lower image cell times spaces bandAt)
open Group17.StableArray (futureArray)
open SHEClosed.Actual.Tight.Series (MarkedPath)
variable {j : Stable.Index} {γ C p₀ : ℝ} {he : 0 < ε}
    {W : Sample j → ℝ} {X : Paths.Process (Sample j)} {x : Paths.Field (Sample j)}
    {μ : State}

theorem chart (j : Stable.Index) (t : ℝ≥0) (y : ℝ) (he : 0 < ε)
    (hh : 0 < h) (ht : 5/4 ≤ (t:ℝ)) (small : h ≤ 1/8)
    {S : Set (Sample j)} (mc : MeasurableSet[DS5.Config.F j t] S)
    (inside : S ⊆ (upper j t y ε h he hh).active) :
    Chart (probLaw j) (DS5.Config.F j) t S (image (lower j t y ε h he hh) S)
      (upper j t y ε h he hh).transform (lower j t y ε h he hh).transform := by
  let B := cell j t y ε h hh
  have box : B.carrier = times t h ×ˢ (spaces y h ×ˢ bandAt ε (h ^ (3/(2*j.val)))) := rfl
  have hd : 0 < h ^ (3/(2*j.val)) := Real.rpow_pos_of_pos hh _
  have before : ∃ u : ℝ≥0, u < t ∧ ∀ p ∈ B.carrier, p.1 ≤ u := by
    refine ⟨((t:ℝ)-h+h/2).toNNReal,?_,?_⟩
    · apply NNReal.coe_lt_coe.mp
      rw [Real.coe_toNNReal _ (by linarith)]
      linarith
    intro p hp
    exact NNReal.coe_le_coe.mp (le_trans (show (p.1:ℝ) ≤ (t:ℝ)-h+h/2 from hp.1.2)
      (Real.le_coe_toNNReal _))
  have up : (upper j t y ε h he hh).rate := DS5.Push.stream_price B box he hd
  have down : (lower j t y ε h he hh).rate := DS5.Push.back_price B box he hd
  obtain ⟨sw,maps⟩ := DS5.Push.stable_swap box he hd before mc inside
  refine Chart.of_cost sw maps (fun _ hx => hx.2) (DS5.Trace.causal
    ((upper j t y ε h he hh).trace up)) (DS5.Trace.causal
    ((lower j t y ε h he hh).trace down)) ?_ (DS5.Push.image_only down)
  have cost := DS5.Trace.completed_cut ((upper j t y ε h he hh).trace up)
    ((upper j t y ε h he hh).cost up) inside
  simpa only [DS5.Push.Switch.transform,ENNReal.coe_one,one_smul] using cost

end DS5.RealRows.Sign
#print axioms DS5.RealRows.Sign.chart
