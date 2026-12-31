import Unified.L15Boundary.CanonicalSwap
import Unified.L15Boundary.CanonicalEarly

/-! Apply the exact conclusion of L09 canonical_white on the completed
space. The coordinate is clipped on the source event selected there. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified
open scoped NNReal ENNReal RealInnerProductSpace ProbabilityTheory
open SHEClosed.Actual SHEClosed.Actual.Limit SHEClosed.Actual.Tight
open DotCM DotCM.Canon DotCM.Mix
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open Unified.Local16 Unified.Local16.Strong
open DS5.Grid
namespace SHEUnified.PairFive.Separate.Canonical
universe u v w
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {E : Type v} [n : MeasurableSpace E]
  (W : WhiteNoise P F) (ν : Measure E) [IsProbabilityMeasure ν]
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 560

open DS5.Gate09
open SHEUnified.PairFive (labels)
open Unified.Couple (whiteCode whiteRect)
variable [F.IsComplete P] [F.IsRightContinuous] {q H a K A h k d R p₀ β L b c C : ℝ} {N : ℕ}
  {X : Paths.Process (Sample W ν)} {δ : Sample W ν → Strong.State}
  {hh : 0 < h}

abbrev cell (p : Trial (law W ν) (Canon.history W ν) q H a K A h) :=
  physical (p.t-h.toNNReal) h.toNNReal p.x

abbrev plusMap (p : Trial (law W ν) (Canon.history W ν) q H a K A h) :=
  T W ν (unitCell (cell W ν p))

abbrev minusMap (p : Trial (law W ν) (Canon.history W ν) q H a K A h) :=
  T W ν (-unitCell (cell W ν p))

theorem from_ticket (p : Trial (law W ν) (Canon.history W ν) q H a K A h)
    (pos : 0 < h) (hu : h ≤ 1)
    (hit : Ticket p X (plusMap W ν p) δ (.white (Canon.driver W ν)) k d R p₀) :
    ∃ S : Set (Sample W ν), Early p S X (futureWhite (Canon.driver W ν))
      (plusMap W ν p) (minusMap W ν p) δ k d p₀ (densityCap R) ∧
      (∀ᵐ z ∂law W ν, z ∈ S → z ∈ selected p X (plusMap W ν p) δ
        (.white (Canon.driver W ν)) k d R ∧ plusMap W ν p z ≠ z) := by
  obtain ⟨S,ms,hsel,prob⟩ := hit
  have small : h.toNNReal ≤ p.t := Real.toNNReal_le_iff_le_coe.mpr (by linarith [p.tx.1])
  have clip : ∀ᵐ z ∂law W ν, z ∈ S → |readCell W ν (cell W ν p) z| ≤ R :=
    hsel.mono fun z hz h => (hz h).1.2.2.2.2.2
  obtain ⟨hb,_,endTime⟩ := physical_bounds (p.t-h.toNNReal) (Real.toNNReal_pos.mpr pos) p.x
  rw [tsub_add_cancel_of_le small] at endTime
  obtain ⟨density,sw,forward⟩ := physical_swap W ν _ hb p.t endTime ms clip
  have inv := T_inverse W ν (-unitCell (cell W ν p))
  rw [neg_neg] at inv
  refine ⟨S,⟨sw,forward,inv,qmp_T W ν _,qmp_T W ν _,
    physical_past W ν _ (Real.toNNReal_pos.mpr pos) _ p.wm,density,?_,prob⟩,hsel⟩
  filter_upwards [hsel] with z hz h
  have cut := (hz h).1
  exact ⟨cut.2.1,cut.2.2.1,cut.2.2.2.1,cut.2.2.2.2.1⟩

/-- The R14 shift coordinate is tested on the physical box starting at
t-h. Its equality with the full-record translation is pointwise. -/
theorem motion (p : Trial (law W ν) (Canon.history W ν) q H a K A h)
    (pos : 0 < h) (hu : h ≤ 1) (i : labels h) (time : (p.t:ℝ) = i.val.1)
    (centre : p.x = i.val.2) (S : Set (Sample W ν)) (r : ℝ) :
    Motion (.white (Canon.driver W ν)) i (plusMap W ν p) S r := by
  have small : h.toNNReal ≤ p.t := Real.toNNReal_le_iff_le_coe.mpr (by linarith [p.tx.1])
  have eq : (cell W ν p).carrier = DS5.Grid.box (i.val.1-h) i.val.2 h := by
    simp only [cell,physical,DS5.Grid.box,NNReal.coe_sub small,Real.coe_toNNReal _ pos.le,time,centre]
  intro j B
  refine ae_of_all _ fun z => ?_
  change DotCM.translate (unitCell (cell W ν p)) (input W ν z).1 (whiteRect j) =
      (input W ν z).1 (whiteRect j) + _
  rw [DotCM.translate,cell_overlap,eq]

theorem from_labels (wt : Weights (law W ν) (Canon.history W ν) X k β L b c C h N hh)
    (i : labels h) (q H K A : ℝ) (hA : 0 < A) (hu : h ≤ 1)
    (hit : ∀ p : Trial (law W ν) (Canon.history W ν) q H (k+1/2) K A h,
      Screen p X k L b C N → ∃ δ, Ticket p X (plusMap W ν p) δ
        (.white (Canon.driver W ν)) k d R p₀) :
    let p := selector wt i q H K A hA
    ∃ δ S, Early p S X (futureWhite (Canon.driver W ν))
      (plusMap W ν p) (minusMap W ν p) δ k d p₀ (densityCap R) ∧
      Motion (.white (Canon.driver W ν)) i (plusMap W ν p) S 0 := by
  intro p
  obtain ⟨δ,ht⟩ := hit p (selector_screen wt i q H K A hA)
  obtain ⟨S,e,_⟩ := from_ticket W ν p hh hu ht
  exact ⟨δ,S,e,motion W ν p hh hu i (mesh_time i) rfl S 0⟩

end SHEUnified.PairFive.Separate.Canonical

