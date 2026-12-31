import DS5R17History
import DS5R17Price
import DS5GateEdit09
import DS5GateStart09
import Unified.L15Boundary.EditInverse

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
open SHEClosed.Actual SHEClosed.Actual.Limit SHEClosed.Actual.Tight
open DotCM DotCM.Canon DotCM.Mix
namespace DS5.WhitePush
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {E : Type*} [n : MeasurableSpace E] (W : WhiteNoise P F)
    (ν : Measure E) [IsProbabilityMeasure ν]

open SHEUnified.PairFive.Repair (Trial)
open SHEUnified.PairFive.Restart (Swap)
open Unified.Couple
open Unified.Local16.Strong (futureWhite)
open DS5.Gate09 (coordinate)
set_option maxHeartbeats 3600000

def cell (r : ℝ≥0) (x h : ℝ) := physical (r - h.toNNReal) h.toNNReal x
def up (r : ℝ≥0) (x h : ℝ) := T W ν (unitCell (cell r x h))
def down (r : ℝ≥0) (x h : ℝ) := T W ν (-unitCell (cell r x h))

theorem cell_times {r : ℝ≥0} (x : ℝ) {h : ℝ} (hh : 0 < h) (hr : h.toNNReal ≤ r) :
    0 < volume.real (cell r x h).carrier ∧
    (∃ u : ℝ≥0, r - h.toNNReal < u ∧ ∀ p ∈ (cell r x h).carrier, (u:ℝ) < p.1) ∧
    ∀ p ∈ (cell r x h).carrier, p.1 ≤ (r:ℝ) := by
  have hp := physical_bounds (r-h.toNNReal) (Real.toNNReal_pos.mpr hh) x
  refine ⟨hp.1,⟨r-h.toNNReal+h.toNNReal/8,?_,?_⟩,?_⟩
  · exact lt_add_of_pos_right _ (div_pos (Real.toNNReal_pos.mpr hh) (by norm_num))
  · intro p e
    have lo : ((r-h.toNNReal : ℝ≥0) : ℝ) + (h.toNNReal:ℝ)/4 ≤ p.1 := e.1.1
    push_cast
    linarith [show 0 < (h.toNNReal:ℝ) from Real.toNNReal_pos.mpr hh]
  · simpa only [cell,tsub_add_cancel_of_le hr] using hp.2.2

variable [F.IsComplete P] [F.IsRightContinuous]
    {q H a K A h R : ℝ} {p : Trial (law W ν) (history W ν) q H a K A h}

theorem physical_pair (hh : 0 < h) (small : h ≤ 1/8)
    (inside : ∀ᵐ z ∂(law W ν).restrict p.cut,
      |coordinate p (.white (driver W ν)) z| ≤ R) :
    let θ := up W ν p.t p.x h
    let η := down W ν p.t p.x h
    let D := η ⁻¹' p.cut
    let B := DS5.Grid.box ((p.t:ℝ)-h) p.x h
    Swap (law W ν) (history W ν) p.t (futureWhite (driver W ν) p.t) p.cut D θ η ∧
      MapsTo θ p.cut D ∧ DS5.Grid.TestDensity (law W ν) p.cut θ (price R) ∧
      (∀ᵐ z ∂(law W ν).restrict p.cut, p.w (θ z) = p.w z) ∧
      (∀ j z, whiteCode (driver W ν) (θ z) j = whiteCode (driver W ν) z j +
        volume.real ((whiteRect j).carrier ∩ B) / Real.sqrt (volume.real B)) := by
  let B := cell p.t p.x h
  have hr : h.toNNReal ≤ p.t := Real.toNNReal_le_iff_le_coe.mpr (by linarith [p.tx.1])
  obtain ⟨vol,⟨u,lt,later⟩,before⟩ := cell_times p.x hh hr
  have mC := (history W ν).le p.t _ p.mc
  have mD := past_T W ν (-unitCell B) p.t p.mc
  have mθ := measurable_T W ν (unitCell B)
  have mη := measurable_T W ν (-unitCell B)
  obtain ⟨cost,back⟩ := exchange W ν B vol mC (R:=R) inside
  refine ⟨⟨⟨p.mc,⟨mθ.aemeasurable,price R,cost⟩,
      fun _ hs => p.mc.inter (past_T W ν _ p.t hs),
      ae_of_all _ (future_fixed W ν before)⟩,mD,mθ,mη,
      fun _ hs => mD.inter (past_T W ν _ p.t hs),
      ae_of_all _ (T_inverse W ν (unitCell B)),
      ae_of_all _ (inverse_T W ν (unitCell B)),price R,back⟩,
      ?_,DS5.Grid.tests_of_image mθ cost,
      ae_restrict_of_ae (weight_fixed W ν lt later p.wm),?_⟩
  · intro z hz
    change T W ν (-unitCell B) (T W ν (unitCell B) z) ∈ p.cut
    rw [T_inverse W ν (unitCell B) z]
    exact hz
  · intro j z
    rw [← DS5.Gate09.trial_box p hh (by linarith)]
    exact value W ν B (whiteRect j) z

#check @physical_pair
#print axioms physical_pair
end DS5.WhitePush
