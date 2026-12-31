import DS5R16First

/-! A full trace invariant under changes of the very first mark.
    Isolation is required only until the next possible arrival. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Unified Unified.Stable
open DS5.Config DS5.First Unified.Theory11.Insertion
open scoped NNReal ENNReal Classical
namespace DS5.Push
set_option maxHeartbeats 2300000
variable {a : Index} {W : Window a} {ν : Input} {p : Point}


def untilTime (W : Window a) (t : ℝ≥0) : Set Point := W.carrier ∩ {p | p.1 ≤ t}
theorem until_meas (W : Window a) (t : ℝ≥0) : MeasurableSet (untilTime W t) :=
  W.measurable.inter (measurableSet_le measurable_fst measurable_const)

def Solo (W : Window a) (ν : Input) (p : Point) : Prop :=
  p ∈ W.carrier ∧ ν {p} = 1 ∧ ∃ t > p.1, ν (untilTime W t \ {p}) = 0

def ready (W : Window a) := {ν : Input | ν W.carrier = 0 ∨ ∃ p, Solo W ν p}

theorem Solo.ne (h : Solo W ν p) : ν W.carrier ≠ 0 :=
  fun e => one_ne_zero (h.2.1.symm.trans (measure_mono_null (singleton_subset_iff.mpr h.1) e))

theorem Solo.only (h : Solo W ν p) {q : Point} (hq : q ∈ points ν W.carrier)
    (le : q.1 ≤ p.1) : q = p := by
  obtain ⟨t,ht,hn⟩ := h.2.2
  by_contra e
  exact hq.2 (measure_mono_null (show {q} ⊆ untilTime W t \ {p} from
    singleton_subset_iff.mpr ⟨⟨hq.1,le.trans ht.le⟩,e⟩) hn)

theorem Solo.select (h : Solo W ν p) : selector ν W.carrier = p := by
  have hp : p ∈ points ν W.carrier := ⟨h.1,h.2.1.trans_ne one_ne_zero⟩
  have ex : ∃ q, IsFirst ν W.carrier q := by
    refine ⟨p,hp,?_⟩
    intro q hq
    rcases le_total p.1 q.1 with le|le
    · exact le
    rw [h.only hq le]
  rw [selector,dif_pos ex]
  exact h.only (Classical.choose_spec ex).1 ((Classical.choose_spec ex).2 p hp)

theorem Solo.move (h : Solo W ν p) {q : Point} (mem : q ∈ W.carrier)
    (time : q.1 = p.1) : Solo W (replace ν p q) q := by
  obtain ⟨t,ht,hn⟩ := h.2.2
  have zero : ∀ S ⊆ untilTime W t, ν.restrict ({p}ᶜ : Set Point) S = 0 := by
    intro S le
    apply measure_mono_null le
    rw [Measure.restrict_apply (until_meas _ _)]
    exact hn
  have hq : q ∈ untilTime W t := ⟨mem,time.trans_le ht.le⟩
  refine ⟨mem,?_,t,time.trans_lt ht,?_⟩
  · rw [replace,Measure.add_apply,zero _ (singleton_subset_iff.mpr hq),zero_add]
    simp
  rw [replace,Measure.add_apply,zero _ sdiff_subset,zero_add,
    Measure.dirac_apply' _ ((until_meas _ _).diff (measurableSet_singleton q))]
  have out : q ∉ untilTime W t \ {q} := fun h => h.2 rfl
  rw [indicator_of_notMem out]

theorem isolate (good : Good ν W.carrier) (ne : ν W.carrier ≠ 0) :
    Solo W ν (selector ν W.carrier) := by
  let p := selector ν W.carrier
  have first : IsFirst ν W.carrier p := selected good ne
  have future : ∃ t > p.1, ∀ q ∈ points ν W.carrier, q.1 ≤ t → q = p := by
    let E := points ν W.carrier \ {p}
    by_cases he : E.Nonempty
    · have fin : E.Finite := (finite_points good).subset sdiff_subset
      obtain ⟨x,hx⟩ := he
      obtain ⟨q,hq',minq⟩ := fin.toFinset.exists_min_image Prod.fst
        ⟨x,fin.mem_toFinset.mpr hx⟩
      have hq := fin.mem_toFinset.mp hq'
      have lt : p.1 < q.1 := (first.2 q hq.1).lt_of_ne (fun e =>
        hq.2 (one_time good first.1.2 hq.1.2 e.symm))
      obtain ⟨t,ht,ht'⟩ := exists_between lt
      exact ⟨t,ht,fun z hz le => by
        by_contra h
        exact ht'.not_ge ((minq z (fin.mem_toFinset.mpr ⟨hz,h⟩)).trans le)⟩
    exact ⟨p.1+1,by simp,fun q hq _ => by
      by_contra h
      exact he ⟨q,hq,h⟩⟩
  obtain ⟨t,lt,uniq⟩ := future
  refine ⟨first.1.1,(atom good first.1.2).1,t,lt,?_⟩
  by_contra h
  obtain ⟨q,hq,nz⟩ := exists_atom good h
  exact hq.2 (uniq q ⟨hq.1.1,nz⟩ hq.1.2)

theorem ready_full (W : Window a) : ∀ᵐ ν ∂law a, ν ∈ ready W := by
  filter_upwards [samples (rawDriver a) W] with ν h
  by_cases he : ν W.carrier = 0
  · exact Or.inl he
  exact Or.inr ⟨_,isolate (W:=W) h he⟩

theorem actual_solo {x : ready W} (h : x.val W.carrier ≠ 0) :
    Solo W x.val (selector x.val W.carrier) := by
  obtain ⟨p,hp⟩ := x.property.resolve_left h
  rw [hp.select]
  exact hp

#print axioms Solo.move
#print axioms ready_full
end DS5.Push
