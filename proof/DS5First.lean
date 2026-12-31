import Unified.Theory09.TimeOrder
import Unified.PoissonUnit
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Basic

/-! First point in an arbitrary finite-intensity measurable window of the
    production PRM. The whenFirst is +∞ on the empty configuration. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Unified.Stable
open Unified.Theory09
open scoped NNReal ENNReal
namespace DS5.First
set_option maxHeartbeats 1300000

variable {N : Measure Point} {E : Set Point} {p q : Point}

/-- Good is proved for every fixed production window below. -/
structure Good (N : Measure Point) (E : Set Point) : Prop where
  finite : ∃ n : ℕ, N E = n
  simple : simpleTimes N
  start : N {p : Point | p.1 = 0} = 0
  marks : ∀ p : Point, N {p} ≠ 0 → 0 < p.2.2

def points (N : Measure Point) (E : Set Point) := {p ∈ E | N {p} ≠ 0}

def IsFirst (N : Measure Point) (E : Set Point) (p : Point) :=
  p ∈ points N E ∧ ∀ q ∈ points N E, p.1 ≤ q.1

def selector (N : Measure Point) (E : Set Point) : Point := by
  classical
  exact if h : ∃ p, IsFirst N E p then Classical.choose h else (0,0,0)

def whenFirst (N : Measure Point) (E : Set Point) : WithTop ℝ≥0 := by
  classical
  exact if N E = 0 then ⊤ else ((selector N E).1 : WithTop ℝ≥0)

def cap (N : Measure Point) (E : Set Point) (T : ℝ≥0) : ℝ≥0 := by
  classical
  exact if N E = 0 then T else min (selector N E).1 T

theorem atom (h : Good N E) (hp : N {p} ≠ 0) :
    N {p} = 1 ∧ N {q : Point | q.1 = p.1} ≤ 1 :=
  MarkedPRM.forall_atoms_of_ae h.simple p hp

theorem supported (h : Good N E) : ∀ᵐ p ∂N, N {p} ≠ 0 :=
  h.simple.mono fun _ hp => ne_of_eq_of_ne hp.1 one_ne_zero

theorem exists_atom (h : Good N E) {S : Set Point} (hs : N S ≠ 0) :
    ∃ p ∈ S, N {p} ≠ 0 := by
  by_contra! he
  exact hs (measure_mono_null (show S ⊆ {p | ¬N {p} ≠ 0} from fun p hp hne => hne (he p hp)) (ae_iff.mp (supported h)))

theorem finite_points (h : Good N E) : (points N E).Finite := by
  classical
  obtain ⟨n,hn⟩ := h.finite
  by_contra hi
  obtain ⟨s,hs,hc⟩ := Set.Infinite.exists_subset_card_eq hi (n+1)
  have hd : PairwiseDisjoint (↑s : Set Point) (fun p => ({p} : Set Point)) := by
    intro i _ j _ ne
    exact disjoint_singleton.mpr ne
  have hm : N (⋃ p ∈ s, ({p} : Set Point)) ≤ N E := measure_mono (by
    intro x hx
    obtain ⟨p,hp,hxp⟩ := mem_iUnion₂.mp hx
    exact (mem_singleton_iff.mp hxp).symm ▸ (hs hp).1)
  rw [measure_biUnion_finset hd (fun p _ => measurableSet_singleton p),hn] at hm
  have he : ∑ p ∈ s, N {p} = (s.card : ℝ≥0∞) := by
    calc
      _ = ∑ _p ∈ s, (1:ℝ≥0∞) :=
        Finset.sum_congr rfl (fun p hp => (atom h (hs hp).2).1)
      _ = _ := by simp
  rw [he,hc] at hm
  exact (Nat.not_succ_le_self n) (Nat.cast_le.mp hm)

theorem exists_first (h : Good N E) (he : N E ≠ 0) : ∃ p, IsFirst N E p := by
  classical
  let f := finite_points h
  obtain ⟨x,hx,hx'⟩ := exists_atom h he
  obtain ⟨p,hp,hm⟩ := f.toFinset.exists_min_image Prod.fst
    ⟨x,f.mem_toFinset.mpr ⟨hx,hx'⟩⟩
  exact ⟨p,f.mem_toFinset.mp hp,fun q hq => hm q (f.mem_toFinset.mpr hq)⟩

theorem selected (h : Good N E) (he : N E ≠ 0) :
    IsFirst N E (selector N E) := by
  classical
  unfold selector
  rw [dif_pos (exists_first h he)]
  exact Classical.choose_spec _

theorem one_time (h : Good N E) (hp : N {p} ≠ 0) (hq : N {q} ≠ 0)
    (ht : q.1 = p.1) : q = p := by
  by_contra hne
  let S := {r : Point | r.1 = p.1}
  have he : N (S \ {p}) = 0 := by
    rw [measure_sdiff (show {p} ⊆ S from singleton_subset_iff.mpr rfl)
      (measurableSet_singleton p).nullMeasurableSet (by rw [(atom h hp).1]; simp),
      (atom h hp).1]
    exact tsub_eq_zero_of_le (atom h hp).2
  exact hq (measure_mono_null (show {q} ⊆ S \ {p} from singleton_subset_iff.mpr ⟨ht,hne⟩) he)

theorem unique (h : Good N E) (hp : IsFirst N E p) (hq : IsFirst N E q) : q = p :=
  one_time h hp.1.2 hq.1.2 (le_antisymm (hq.2 p hp.1) (hp.2 q hq.1))

theorem facts (h : Good N E) (he : N E ≠ 0) :
    let p := selector N E
    p ∈ E ∧ 0 < p.1 ∧ 0 < p.2.2 ∧ N {p} = 1 ∧ ∀ q, IsFirst N E q → q = p := by
  have hp := selected h he
  refine ⟨hp.1.1,?_,h.marks _ hp.1.2,(atom h hp.1.2).1,fun _ hq => unique h hp hq⟩
  exact lt_of_le_of_ne bot_le (fun ht =>
    hp.1.2 (measure_mono_null (singleton_subset_iff.mpr ht.symm) h.start))

def clipped (E : Set Point) (s : ℝ≥0) := E ∩ {p : Point | p.1 ≤ s}

theorem reached (h : Good N E) (s : ℝ≥0) :
    whenFirst N E ≤ (s : WithTop ℝ≥0) ↔ N (clipped E s) ≠ 0 := by
  classical
  by_cases hz : N E = 0
  · have he : N (clipped E s) = 0 := measure_mono_null inter_subset_left hz
    simp only [whenFirst,hz,ite_true,he,ne_eq,not_true_eq_false,iff_false]
    exact not_le.mpr (WithTop.coe_lt_top s)
  have hp := selected h hz
  rw [whenFirst,if_neg hz,WithTop.coe_le_coe]
  constructor
  · intro ht h0
    exact hp.1.2 (measure_mono_null (show {selector N E} ⊆ clipped E s from singleton_subset_iff.mpr ⟨hp.1.1,ht⟩) h0)
  · intro hne
    obtain ⟨q,hq,hn⟩ := exists_atom h hne
    exact (hp.2 q ⟨hq.1,hn⟩).trans hq.2

/-- The actual stopped measure contains exactly the first atom,
    with its original time, spatial coordinate and mark. -/
theorem stopped (h : Good N E) (he : N E ≠ 0) {T : ℝ≥0}
    (ht : ∀ p ∈ E, p.1 ≤ T) :
    N.restrict (clipped E (cap N E T)) = Measure.dirac (selector N E) := by
  classical
  have hp := selected h he
  have hc : cap N E T = (selector N E).1 := by
    rw [cap,if_neg he,min_eq_left (ht _ hp.1.1)]
  rw [hc]
  have e : clipped E (selector N E).1 =ᵐ[N] ({selector N E} : Set Point) := by
    filter_upwards [supported h] with q hq
    constructor
    · intro hmem
      exact one_time h hp.1.2 hq (le_antisymm hmem.2 (hp.2 q ⟨hmem.1,hq⟩))
    · intro hmem
      rw [mem_singleton_iff.mp hmem]
      exact ⟨hp.1.1,show (selector N E).1 ≤ _ from le_rfl⟩
  rw [Measure.restrict_congr_set e,Measure.restrict_singleton,(atom h hp.1.2).1,one_smul]

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {a : Index} (D : MarkedPRM a P F) (W : Window a)

theorem samples : ∀ᵐ ω ∂P, Good (D.N ω) W.carrier := by
  have h0 := D.N_null_of_intensity_null (measurableSet_eq_fun measurable_fst measurable_const)
    (time_fibre_null a 0)
  filter_upwards [D.version W,sample_simple D,h0,D.all_atoms_positive] with ω he hs hz hp
  exact ⟨⟨D.count W ω,he⟩,hs,hz,hp⟩

theorem stopping [F.IsComplete P] :
    IsStoppingTime F (fun ω => whenFirst (D.N ω) W.carrier) := by
  intro s
  let V : Window a := ⟨clipped W.carrier s,
    W.measurable.inter (measurableSet_le measurable_fst measurable_const),
    ne_top_of_le_ne_top W.finite (measure_mono inter_subset_left)⟩
  have hv : MeasurableSet[F s] {ω | D.count V ω = 0} :=
    D.past s V (fun _ h => h.2) (measurableSet_singleton 0)
  apply Filtration.IsComplete.measurableSet_of_ae_eq (μ:=P) hv.compl
  filter_upwards [samples D W,D.version V] with ω hw he
  change whenFirst (D.N ω) W.carrier ≤ (s : WithTop ℝ≥0) ↔ ¬ D.count V ω = 0
  rw [reached hw]
  change D.N ω V.carrier ≠ 0 ↔ ¬ D.count V ω = 0
  simp only [he,ne_eq,Nat.cast_eq_zero]

theorem cap_le (N : Measure Point) (E : Set Point) (T : ℝ≥0) : cap N E T ≤ T := by
  classical
  unfold cap
  split
  · exact le_rfl
  · exact min_le_right _ _

theorem stopping_cap [F.IsComplete P] (T : ℝ≥0) :
    IsStoppingTime F (fun ω => (cap (D.N ω) W.carrier T : WithTop ℝ≥0)) := by
  classical
  intro s
  by_cases h : T ≤ s
  · have eq : {ω | (cap (D.N ω) W.carrier T : WithTop ℝ≥0) ≤ s} = univ :=
      eq_univ_of_forall fun ω => WithTop.coe_le_coe.mpr ((cap_le _ _ _).trans h)
    rw [eq]
    exact MeasurableSet.univ
  · have eq : {ω | (cap (D.N ω) W.carrier T : WithTop ℝ≥0) ≤ s} =
        {ω | whenFirst (D.N ω) W.carrier ≤ (s : WithTop ℝ≥0)} := by
      ext ω
      simp only [mem_setOf_eq,WithTop.coe_le_coe]
      by_cases hz : D.N ω W.carrier = 0 <;>
        simp only [cap,whenFirst,hz,↓reduceIte,WithTop.coe_le_coe,h,min_le_iff,
          not_le.mpr (WithTop.coe_lt_top s),or_false]
    rw [eq]
    exact stopping D W s

#print axioms samples
#print axioms unique
#print axioms selected
#print axioms stopped
#print axioms stopping
#print axioms stopping_cap
end DS5.First
