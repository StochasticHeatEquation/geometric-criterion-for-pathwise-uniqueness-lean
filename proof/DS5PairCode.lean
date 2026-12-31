import DS5Growth
import Unified.Local16.StrongBorel

/-! The unrestricted tube and its terminal size-bias read are Borel
    observables of the complete ordered pair of paths. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace Unified.Local16.Strong
open scoped NNReal ENNReal
namespace DS5.Success
set_option maxHeartbeats 450000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard

variable {Ω : Type*} [m : MeasurableSpace Ω] {u : ℝ≥0}
theorem raw_hit (A B : ℝ≥0 → Ω → ℝ)
    (ma : ∀ t ≤ u, Measurable (A t))
    (mb : ∀ t ≤ u, Measurable (B t))
    (ra : ∀ ω t, ContinuousWithinAt (fun s => A s ω) (Ici t) t)
    (rb : ∀ ω t, ContinuousWithinAt (fun s => B s ω) (Ici t) t) :
    MeasurableSet {ω | ∃ t ≤ u, A t ω < B t ω} := by
  let E (t : ℝ≥0) := {ω | A t ω < B t ω}
  let d := denseSeq ℝ≥0
  have em (t : ℝ≥0) (ht : t ≤ u) : MeasurableSet (E t) :=
    measurableSet_lt (ma t ht) (mb t ht)
  suffices eq : {ω | ∃ t ≤ u, A t ω < B t ω} = E u ∪ ⋃ n : ℕ, E (min (d n) u) by
    rw [eq]
    exact (em u le_rfl).union (MeasurableSet.iUnion fun n => em _ (min_le_right _ _))
  ext ω
  constructor
  · rintro ⟨t,ht,h⟩
    rcases ht.eq_or_lt with he | hl
    · subst t
      exact Or.inl h
    have he : {v | A v ω < B v ω} ∈ 𝓝[>] t :=
      ((ra ω t).mono Ioi_subset_Ici_self).tendsto.eventually_lt
        ((rb ω t).mono Ioi_subset_Ici_self).tendsto h
    obtain ⟨b,hb',hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hl).mp he
    obtain ⟨n,hn⟩ := (denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo
      (Set.nonempty_Ioo.mpr (lt_min (show t < b from hb') hl))
    have hn' : d n < b ∧ d n < u := lt_min_iff.mp hn.2
    refine Or.inr (mem_iUnion.mpr ⟨n,?_⟩)
    rw [min_eq_left hn'.2.le]
    exact hsub ⟨hn.1,hn'.1⟩
  · rintro (hu | hd)
    · exact ⟨u,le_rfl,hu⟩
    obtain ⟨n,hn⟩ := mem_iUnion.mp hd
    exact ⟨min (d n) u,min_le_right _ _,hn⟩


abbrev Pair := Cad × Cad
def diff (t : ℝ≥0) (p : Pair) : ℝ :=
  ((p.1.val t).mass : ℝ) - ((p.2.val t).mass : ℝ)

theorem diff_meas (t : ℝ≥0) : Measurable (diff t) := by
  have hs : Measurable (fun p : Cad => ((p.val t).mass : ℝ)) :=
    Unified.Clock.measurable_mass.comp ((measurable_pi_apply t).comp measurable_subtypeVal)
  exact (hs.comp measurable_fst).sub (hs.comp measurable_snd)

theorem diff_rc (p : Pair) (t : ℝ≥0) :
    ContinuousWithinAt (fun s => diff s p) (Ici t) t := by
  have h (x : Cad) : ContinuousWithinAt (fun s => ((x.val s).mass : ℝ)) (Ici t) t :=
    ((NNReal.continuous_coe.comp FiniteMeasure.continuous_mass).tendsto _).comp
      (continuousWithinAt_Ioi_iff_Ici.mp (x.property.isRightContinuous t)).tendsto
  exact (h p.1).sub (h p.2)

def event (J : ℕ) (H R : ℝ) := tube diff diff (floorAt J H R) R (last J)

theorem event_meas (J : ℕ) (H R : ℝ) : MeasurableSet (event J H R) := by
  let f := floorAt J H R
  have e : event J H R =
      ({ω | ∃ t ≤ last J, diff t ω < f t} ∪ {ω | ∃ t ≤ last J, R < diff t ω})ᶜ := by
    ext ω
    simp only [event,tube,mem_setOf_eq,mem_compl_iff,mem_union,not_or,not_exists,not_and,not_lt]
    constructor
    · exact fun h => ⟨fun t ht => (h t ht).1,fun t ht => (h t ht).2⟩
    · exact fun h t ht => ⟨h.1 t ht,h.2 t ht⟩
  rw [e]
  refine MeasurableSet.compl (MeasurableSet.union ?_ ?_)
  · exact raw_hit diff (fun t _ => f t)
      (fun t _ => diff_meas t) (fun _ _ => measurable_const) diff_rc
      (fun _ _ => (floor_cont J H R).continuousWithinAt)
  · exact raw_hit (fun _ _ => R) diff (fun _ _ => measurable_const) (fun t _ => diff_meas t)
      (fun _ _ => continuousWithinAt_const) diff_rc

def pay (J : ℕ) (H R : ℝ) := (event J H R).indicator (diff 2)

theorem pay_meas (J : ℕ) (H R : ℝ) : Measurable (pay J H R) :=
  (diff_meas 2).indicator (event_meas J H R)

def process (Z : Ω → Pair) (t : ℝ≥0) (ω : Ω) := diff t (Z ω)

theorem pay_eq (Z : Ω → Pair) (J : ℕ) (H R : ℝ) :
    (fun ω => pay J H R (Z ω)) =
      (tube (process Z) (process Z) (floorAt J H R) R (last J)).indicator (process Z 2) := by
  funext ω
  by_cases h : Z ω ∈ event J H R
  · exact (indicator_of_mem h (diff 2)).trans (indicator_of_mem
      (show ω ∈ tube (process Z) (process Z) (floorAt J H R) R (last J) from h)
      (process Z 2)).symm
  · exact (indicator_of_notMem h (diff 2)).trans (indicator_of_notMem
      (show ω ∉ tube (process Z) (process Z) (floorAt J H R) R (last J) from h)
      (process Z 2)).symm

def readPair {E : Type*} (f : Reader E) (x y : State) (z : E) : Pair :=
  (f (x,z),f (y,z))

theorem pair_meas {E : Type*} [MeasurableSpace E] {f : Reader E}
    (hf : Measurable f) (x y : State) : Measurable (readPair f x y) :=
  (hf.comp measurable_prodMk_left).prodMk (hf.comp measurable_prodMk_left)

#print axioms raw_hit
#print axioms diff_rc
#print axioms event_meas
#print axioms pay_eq
end DS5.Success
