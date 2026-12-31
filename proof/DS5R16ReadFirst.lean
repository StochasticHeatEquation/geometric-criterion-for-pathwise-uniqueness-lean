import DS5R16Solo

/-! Reading an isolated first arrival using only the available counts.
    The final time is included even for a jump exactly at the cut. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Unified Unified.Stable
open DS5.Config DS5.First Unified.Theory11.Insertion
open scoped NNReal ENNReal Classical
namespace DS5.Push
set_option maxHeartbeats 2300000
variable {a : Index} {W : Window a} {ν : Input} {p : Point}


open TopologicalSpace

def sees (W : Window a) (I B : Set Point) : Set (ready W) :=
  {x | x.val W.carrier ≠ 0 ∧ selector x.val W.carrier ∈ I ∧
    selector x.val W.carrier ∈ B}

def lowerTime (I : Set Point) := ∀ y ∈ I, ∀ p : Point, p.1 ≤ y.1 → p ∈ I

variable {I B : Set Point}

theorem sees_iff (low : lowerTime I) (x : ready W) :
    x ∈ sees W I B ↔ ∃ n : ℕ,
      x.val (past W n ∩ I) ≠ 0 ∧ x.val ((past W n ∩ I) \ B) = 0 := by
  let p := selector x.val W.carrier
  constructor
  · rintro ⟨hn,hp,hb⟩
    obtain ⟨_,one,t,ht,void⟩ := actual_solo (x:=x) hn
    obtain ⟨_,⟨n,rfl⟩,lo,hi⟩ := (denseRange_denseSeq ℝ≥0).exists_between ht
    refine ⟨n,?_,measure_mono_null ?_ void⟩
    · have sub : {p} ⊆ past W n ∩ I :=
        singleton_subset_iff.mpr ⟨⟨(actual_solo (x:=x) hn).1,lo.le⟩,hp⟩
      exact fun e => one_ne_zero (one.symm.trans (measure_mono_null sub e))
    · intro y hy
      refine ⟨⟨hy.1.1.1,hy.1.1.2.trans hi.le⟩,?_⟩
      intro h
      exact hy.2 ((mem_singleton_iff.mp h).symm ▸ hb)
  rintro ⟨n,nonzero,zero⟩
  have ne : x.val W.carrier ≠ 0 :=
    fun e => nonzero (measure_mono_null (fun _ h => h.1.1) e)
  obtain ⟨mem,one,t,ht,void⟩ := actual_solo (x:=x) ne
  have witness : ∃ q ∈ past W n ∩ I, p.1 ≤ q.1 := by
    by_contra! none
    apply nonzero
    apply measure_mono_null _ void
    intro q h
    exact ⟨⟨h.1.1,(none q h).le.trans ht.le⟩,fun e =>
      (none q h).ne (congrArg Prod.fst (mem_singleton_iff.mp e))⟩
  obtain ⟨q,hq,le⟩ := witness
  have hp := low q hq.2 p le
  refine ⟨ne,hp,?_⟩
  by_contra out
  have sub : {p} ⊆ (past W n ∩ I) \ B :=
    singleton_subset_iff.mpr ⟨⟨⟨mem,le.trans hq.1.2⟩,hp⟩,out⟩
  exact one_ne_zero (one.symm.trans (measure_mono_null sub zero))

def Counts (W : Window a) (I : Set Point) (m : MeasurableSpace (ready W)) :=
  ∀ B : Set Point, MeasurableSet B → B ⊆ I → Measurable[m] (fun x : ready W => x.val B)

theorem reads {m : MeasurableSpace (ready W)} (low : lowerTime I) (mi : MeasurableSet I)
    (obs : Counts W I m) (mb : MeasurableSet B) :
    MeasurableSet[m] (sees W I B) := by
  letI : MeasurableSpace (ready W) := m
  have eq : sees W I B = ⋃ n : ℕ,
      ({x : ready W | x.val (past W n ∩ I) ≠ 0} ∩
      {x : ready W | x.val ((past W n ∩ I) \ B) = 0}) := by
    ext x
    rw [sees_iff low,mem_iUnion]
    rfl
  rw [eq]
  apply MeasurableSet.iUnion
  intro n
  have hs : MeasurableSet (past W n ∩ I) := (until_meas W (denseSeq ℝ≥0 n)).inter mi
  exact (measurableSet_eq_fun (obs _ hs inter_subset_right) measurable_const).compl.inter
    (measurableSet_eq_fun (obs _ (hs.diff mb) (sdiff_subset.trans inter_subset_right))
      measurable_const)

open DS5.Trace (On)
theorem all_counts (W : Window a) : Counts W univ inferInstance :=
  fun _ ms _ => (Measure.measurable_coe ms).comp measurable_subtype_coe

def seenBy (t : ℝ≥0) : Set Point := {p | p.1 ≤ t}

theorem time_counts (W : Window a) (t : ℝ≥0) :
    Counts W (seenBy t) (On (ready W) (rawCounts t)) := by
  intro B mb before
  have h : Measurable[rawCounts t] (fun ν : Input => ν B) := by
    rw [measurable_iff_comap_le]
    exact le_iSup (fun k : {B : Set Point // MeasurableSet B ∧ ∀ p ∈ B, p.1 ≤ t} =>
      MeasurableSpace.comap (fun ν : Input => ν k.val) inferInstance) ⟨B,mb,fun _ h => before h⟩
  exact Measurable.comp h (Measurable.of_comap_le le_rfl)

#print axioms reads
#print axioms time_counts
end DS5.Push
