import Unified.Laplace30.PartsBridge
open MeasureTheory Filter Set SheTheorem
open Unified.Theory12 Unified.Theory12.DC30
open Unified.Local16 Unified.Local17.Physical
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Laplace30.MarkedGrid
universe u
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 150000
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {α γ : ℝ} {T : ℝ≥0} {K : Terminal} {Y : DualOrder.GridFamily Ω}
    {U : State → Paths.Process Ω} {d : ClockRoot.Driver P F α} {B : Strong.Fixed α}
    {g : ℝ →ᵇ ℝ} {a : Stable.Index} {D : Stable.MarkedPRM a P F}
    {b : Strong.Fixed a.val} {μ : State} {Z : Paths.Process Ω} {v : Paths.Field Ω}
local instance : BorelSpace State := Theory15.stateBorel

variable {S : Strip} {H : ℝ≥0} {k n : ℕ}

open ProbabilityTheory TopologicalSpace

def pastWindow (W : Stable.Window a) (t : ℝ≥0) : Stable.Window a :=
  W.take {p | p.1 ≤ t} (measurableSet_le measurable_fst measurable_const)

/-- First atom of the window. Prefix counts are only used at countably many times
so that the exceptional set in the identification with N is uniform. -/
def firstMark (D : Stable.MarkedPRM a P F) (W : Stable.Window a) (ω : Ω) : WithTop ℝ≥0 :=
  ⨅ n : ℕ, if 0 < D.count (pastWindow W (denseSeq ℝ≥0 n)) ω then
    (denseSeq ℝ≥0 n : WithTop ℝ≥0) else ⊤

omit [F.IsComplete P] in
theorem firstMark_stop (D : Stable.MarkedPRM a P F) (W : Stable.Window a) :
    IsStoppingTime F (firstMark D W) := by
  apply isStoppingTime_of_measurableSet_lt_of_isRightContinuous
  intro t
  have eq : {ω | firstMark D W ω < (t : WithTop ℝ≥0)} =
      ⋃ n : ℕ, {ω | denseSeq ℝ≥0 n < t ∧
        0 < D.count (pastWindow W (denseSeq ℝ≥0 n)) ω} := by
    ext ω
    simp only [mem_ofPred_eq,firstMark,iInf_lt_iff,mem_iUnion]
    apply exists_congr
    intro n
    split_ifs with h
    · exact ⟨fun l => ⟨WithTop.coe_lt_coe.mp l,h⟩,fun l => WithTop.coe_lt_coe.mpr l.1⟩
    · exact ⟨fun l => (not_top_lt l).elim,fun l => (h l.2).elim⟩
  rw [eq]
  refine MeasurableSet.iUnion fun n => ?_
  by_cases h : denseSeq ℝ≥0 n < t
  · simp only [h,true_and]
    exact measurableSet_lt measurable_const
      (D.past t _ fun _ hp => le_trans hp.2 h.le)
  · simp [h]

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem firstMark_top (D : Stable.MarkedPRM a P F) (W : Stable.Window a) :
    ∀ᵐ ω ∂P, ω ∈ quiet D W → firstMark D W ω = ⊤ := by
  filter_upwards [D.version W,ae_all_iff.mpr (fun n =>
    D.version (pastWindow W (denseSeq ℝ≥0 n)))] with ω hw hc
  intro hq
  change D.count W ω = 0 at hq
  rw [hq,Nat.cast_zero] at hw
  refine top_unique (le_iInf fun n => ?_)
  have hz := measure_mono_null
    (show (pastWindow W (denseSeq ℝ≥0 n)).carrier ⊆ W.carrier from inter_subset_left) hw
  rw [hc n,Nat.cast_eq_zero] at hz
  simp [hz]

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem firstMark_before (D : Stable.MarkedPRM a P F) (W : Stable.Window a) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ firstMark D W ω →
      D.N ω (W.carrier ∩ {p | p.1 < t}) = 0 := by
  filter_upwards [ae_all_iff.mpr (fun n => D.version (pastWindow W (denseSeq ℝ≥0 n)))]
    with ω hw
  intro t ht
  let E (n : ℕ) := if denseSeq ℝ≥0 n < t then
    (pastWindow W (denseSeq ℝ≥0 n)).carrier else ∅
  have hz (n : ℕ) : D.N ω (E n) = 0 := by
    by_cases h : denseSeq ℝ≥0 n < t
    · have hn : ¬0 < D.count (pastWindow W (denseSeq ℝ≥0 n)) ω := by
        intro h'
        have he := (le_iInf_iff.mp ht) n
        rw [ite_eq_left h',WithTop.coe_le_coe] at he
        exact h.not_ge he
      unfold E
      rw [ite_eq_left h,hw n,Nat.eq_zero_of_not_pos hn,Nat.cast_zero]
    · simp [E,h]
  refine measure_mono_null ?_ (measure_iUnion_null hz)
  rintro p ⟨hp,ht'⟩
  obtain ⟨n,hn⟩ := (denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo
    (nonempty_Ioo.mpr (show p.1 < t from ht'))
  refine mem_iUnion.mpr ⟨n,?_⟩
  unfold E
  rw [ite_eq_left hn.2]
  exact ⟨hp,hn.1.le⟩

end Unified.Laplace30.MarkedGrid
