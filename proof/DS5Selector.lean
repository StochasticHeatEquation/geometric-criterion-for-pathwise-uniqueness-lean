import DS5First

/-! Measurable selection from the counting sigma field after completion.
    For a nonempty window, membership of its first point in B is equivalent
    to equality of the first times for E and E ∩ B. -/
noncomputable section
open MeasureTheory Set Filter Unified.Stable
open scoped NNReal ENNReal
namespace DS5.First
set_option maxHeartbeats 1100000
variable {N : Measure Point} {E B : Set Point}

theorem first_in_iff (h : Good N E) (hb : Good N (E ∩ B)) (he : N E ≠ 0) :
    selector N E ∈ B ↔ whenFirst N E = whenFirst N (E ∩ B) := by
  classical
  have hp := selected h he
  constructor
  · intro hm
    have hs : N (E ∩ B) ≠ 0 :=
      fun hz => hp.1.2 (measure_mono_null (show {selector N E} ⊆ E ∩ B from singleton_subset_iff.mpr ⟨hp.1.1,hm⟩) hz)
    have hp' : IsFirst N (E ∩ B) (selector N E) :=
      ⟨⟨⟨hp.1.1,hm⟩,hp.1.2⟩,fun q hq => hp.2 q ⟨hq.1.1,hq.2⟩⟩
    have e := unique hb hp' (selected hb hs)
    rw [whenFirst,whenFirst,if_neg he,if_neg hs,e]
  · intro ht
    by_cases hz : N (E ∩ B) = 0
    · rw [whenFirst,whenFirst,if_neg he,if_pos hz] at ht
      exact False.elim ((WithTop.coe_lt_top _).ne ht)
    have hq := selected hb hz
    have eq : (selector N (E ∩ B)).1 = (selector N E).1 := by
      rw [whenFirst,whenFirst,if_neg he,if_neg hz] at ht
      exact WithTop.coe_injective ht.symm
    rw [← one_time h hp.1.2 hq.1.2 eq]
    exact hq.1.1.2

theorem empty (hz : N E = 0) : selector N E = (0,0,0) := by
  classical
  have h : ¬ ∃ p, IsFirst N E p := by
    rintro ⟨p,hp⟩
    exact hp.1.2 (measure_mono_null (singleton_subset_iff.mpr hp.1.1) hz)
  rw [selector,dif_neg h]

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {a : Index} (D : MarkedPRM a P F) (W : Window a)

def site (ω : Ω) := selector (D.N ω) W.carrier
def present : Set Ω := {ω | D.N ω W.carrier ≠ 0}

theorem present_meas : MeasurableSet (present D W) :=
  D.eval _ W.measurable (measurableSet_singleton 0).compl

theorem site_meas [F.IsComplete P] : Measurable (site D W) := by
  intro B hb
  let V : Window a := ⟨W.carrier ∩ B,W.measurable.inter hb,
    ne_top_of_le_ne_top W.finite (measure_mono inter_subset_left)⟩
  let U := {ω | whenFirst (D.N ω) W.carrier = whenFirst (D.N ω) V.carrier}
  let A := (present D W ∩ U) ∪ ((present D W)ᶜ ∩ { _ω : Ω | ((0,0,0) : Point) ∈ B})
  have hu : MeasurableSet U :=
    measurableSet_eq_fun (stopping D W).measurable' (stopping D V).measurable'
  have ha : MeasurableSet A := ((present_meas D W).inter hu).union
    ((present_meas D W).compl.inter (measurable_const hb))
  have he : site D W ⁻¹' B =ᵐ[P] A := by
    filter_upwards [samples D W,samples D V] with ω hw hv
    by_cases hn : D.N ω W.carrier = 0
    · simp [site,A,present,hn,empty hn]
    · simpa only [A,present,site,U,mem_preimage,mem_setOf_eq,mem_union,mem_inter_iff,
        mem_compl_iff,hn,ne_eq,not_false_eq_true,not_true_eq_false,true_and,false_and,
        or_false] using first_in_iff (B:=B) hw hv hn
  rw [← symmDiff_symmDiff_cancel_left A (site D W ⁻¹' B)]
  exact ha.symmDiff (F.le 0 _ (Filtration.IsComplete.measurableSet_of_null
    (𝓕:=F) (measure_symmDiff_eq_zero_iff.mpr he.symm) 0))

theorem first_at :
    ∀ᵐ ω ∂P, ω ∈ present D W →
      IsFirst (D.N ω) W.carrier (site D W ω) ∧
      0 < (site D W ω).1 ∧ 0 < (site D W ω).2.2 ∧ D.N ω {site D W ω} = 1 := by
  filter_upwards [samples D W] with ω h
  intro hw
  obtain ⟨_,ht,hz,hm,_⟩ := facts h hw
  exact ⟨selected h hw,ht,hz,hm⟩

#print axioms first_in_iff
#print axioms empty
#print axioms site_meas
#print axioms first_at
end DS5.First
