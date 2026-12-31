import Unified.Theory11.Arc
import Unified.Theory11.Observations
noncomputable section
open Set Filter MeasureTheory TopologicalSpace Unified.Stable
open scoped NNReal ENNReal Topology
namespace Unified.Theory11

variable {D : Finset ℤ} {P : Model D} {M : ℝ} {s t T u : ℝ≥0}
    {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℝ≥0 m} {α : Index} {N : MarkedPRM α μ F} {X Y : Ω → Path D}
    {x y : Path D} {a b : Ω → State D} {τ r : Ω → ℝ≥0}
    {g f : Ω × Point → ℝ} {I J : ℝ≥0 → Ω → ℝ}


def upperBox (P : Model D) (M : ℝ) (t : ℝ≥0) (i : ↥D) :=
  Ioc 0 t ×ˢ Ico (cell P i) (cell P i + P.l) ×ˢ Ioi M

def upperCells (P : Model D) (α : Index) (hM : 0 < M) (t : ℝ≥0) : Window α where
  carrier := ⋃ i, upperBox P M t i
  measurable := MeasurableSet.iUnion fun _ =>
    measurableSet_Ioc.prod (measurableSet_Ico.prod measurableSet_Ioi)
  finite := by
    apply ne_of_lt
    apply (measure_iUnion_fintype_le _ _).trans_lt
    apply ENNReal.sum_lt_top.mpr
    intro i _
    rw [upperBox,intensity_rectangle,marks_above α hM,Real.volume_Ico,
      ← show clock = (volume : Measure ℝ).comap NNReal.toReal from rfl,
      clock_Ioc (show (0:ℝ≥0) ≤ t from bot_le)]
    finiteness

structure Above (P : Model D) (M : ℝ) (ν : Measure Point) (s u : ℝ≥0) (l : List Point) : Prop where
  ord : l.Pairwise (fun q p => q.1 < p.1)
  mem : ∀ q, q ∈ l ↔ q.1 ∈ Ioc s u ∧ ν {q} ≠ 0 ∧ ∃ i, large P M i q
  unit : ∀ q ∈ l, ν {q} = 1

variable {ν : Measure Point} {l : List Point} {q : Point}

def token (l : List Point) (n : ℕ) : Point := l[n]?.getD 0

def markEnd (u : ℝ≥0) (q : Point) : ℝ≥0 := if q = 0 then u else q.1

def edge (s u : ℝ≥0) (l : List Point) : ℕ → ℝ≥0
  | 0 => s
  | n+1 => markEnd u (token l n)

lemma token_head (q : Point) (l : List Point) : token (q::l) 0 = q := rfl

lemma token_tail (q : Point) (l : List Point) (n : ℕ) :
    token (q::l) (n+1) = token l n := rfl

lemma edge_shift (hq : 0 < q.1) (s u : ℝ≥0) (l : List Point) (n : ℕ) :
    edge s u (q::l) (n+1) = edge q.1 u l n := by
  cases n with
  | zero =>
    have hz : q ≠ 0 := fun he => by simp [he] at hq
    simp [edge,markEnd,token_head,hz]
  | succ n => rfl

lemma above_tail (h : Above P M ν s u (q::l)) : Above P M ν q.1 u l := by
  obtain ⟨hh,ho⟩ := List.pairwise_cons.mp h.ord
  have hq := (h.mem q).mp List.mem_cons_self
  refine ⟨ho,fun p => ?_,fun p hp => h.unit p (List.mem_cons_of_mem q hp)⟩
  constructor
  · intro hp
    obtain ⟨ht,ha⟩ := (h.mem p).mp (List.mem_cons_of_mem q hp)
    exact ⟨⟨hh p hp,ht.2⟩,ha⟩
  · rintro ⟨ht,ha⟩
    have hp := (h.mem p).mpr ⟨⟨hq.1.1.trans ht.1,ht.2⟩,ha⟩
    exact (List.mem_cons.mp hp).resolve_left fun he => ht.1.ne (congrArg Prod.fst he.symm)

lemma one_at (h : Above P M ν s u l) (n : ℕ) :
    One P M ν (edge s u l n) (edge s u l (n+1)) (token l n) := by
  induction l generalizing s n with
  | nil =>
    have he (k : ℕ) : edge s u [] (k+1) = u := by simp [edge,token,markEnd]
    rw [he]
    refine ⟨?_,Or.inl (by simp [token])⟩
    intro p hp ht i hi
    cases n with
    | zero => exact (List.not_mem_nil ((h.mem p).mpr ⟨ht,hp,i,hi⟩)).elim
    | succ n =>
      rw [he] at ht
      exact (ht.1.not_ge ht.2).elim
  | cons q l ih =>
    obtain ⟨ht,_,hi⟩ := (h.mem q).mp List.mem_cons_self
    have hz : 0 < q.1 := lt_of_le_of_lt bot_le ht.1
    cases n with
    | succ n => rw [edge_shift hz,edge_shift hz,token_tail]; exact ih (above_tail h) n
    | zero =>
      rw [edge_shift hz,token_head,edge,edge]
      refine ⟨?_,Or.inr ⟨ht.1,rfl,h.unit q List.mem_cons_self,hi⟩⟩
      intro p hp hv i hj
      have he := (h.mem p).mpr ⟨⟨hv.1,hv.2.trans ht.2⟩,hp,i,hj⟩
      exact (List.mem_cons.mp he).resolve_right fun hl =>
        hv.2.not_gt ((List.pairwise_cons.mp h.ord).1 p hl)

lemma edge_bounds (hs : s ≤ u) (ho : l.Pairwise (fun q p => q.1 < p.1))
    (hb : ∀ p ∈ l, p.1 ∈ Ioc s u) (n : ℕ) :
    edge s u l n ≤ edge s u l (n+1) ∧ edge s u l (n+1) ≤ u ∧
      (edge s u l n = edge s u l (n+1) → token l n = 0) := by
  induction l generalizing s n with
  | nil => cases n <;> simp [edge,token,markEnd,hs]
  | cons q l ih =>
    have ht := hb q List.mem_cons_self
    have hz : 0 < q.1 := lt_of_le_of_lt bot_le ht.1
    cases n with
    | zero =>
      rw [edge_shift hz,edge,edge]
      exact ⟨ht.1.le,ht.2,fun h => (ht.1.ne h).elim⟩
    | succ n =>
      rw [edge_shift hz,edge_shift hz,token_tail]
      exact ih ht.2 (List.pairwise_cons.mp ho).2 (fun p hp =>
        ⟨(List.pairwise_cons.mp ho).1 p hp,(hb p (List.mem_cons_of_mem q hp)).2⟩) n

def prefixAt (l : List Point) (t : ℝ≥0) := l.filter (fun q => decide (q.1 ≤ t))

lemma token_prefix (ho : l.Pairwise (fun q p => q.1 < p.1)) (n : ℕ) (t : ℝ≥0) :
    token (prefixAt l t) n = if (token l n).1 ≤ t then token l n else 0 := by
  induction l generalizing n with
  | nil => simp [prefixAt,token]
  | cons q l ih =>
    obtain ⟨hh,hp⟩ := List.pairwise_cons.mp ho
    by_cases ht : q.1 ≤ t
    · have he : prefixAt (q::l) t = q :: prefixAt l t := by simp [prefixAt,ht]
      rw [he]
      cases n with
      | zero => simp [token_head,ht]
      | succ n => rw [token_tail,token_tail,ih hp]
    · have he : prefixAt (q::l) t = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro p h
        rcases List.mem_cons.mp h with rfl|hm
        · simp [ht]
        · simp [(not_le.mpr ((lt_of_not_ge ht).trans (hh p hm)))]
      rw [he]
      by_cases hv : n < (q::l).length
      · have h : token (q::l) n ∈ q::l := by
          simp only [token,List.getElem?_eq_getElem hv,Option.getD_some]
          exact List.getElem_mem _
        have hk : ¬(token (q::l) n).1 ≤ t := by
          rcases List.mem_cons.mp h with h|h
          · rwa [h]
          exact not_le.mpr ((lt_of_not_ge ht).trans (hh _ h))
        simp [hk,show token [] n = 0 by simp [token]]
      · simp [token,List.getElem?_eq_none (le_of_not_gt hv)]


lemma prefix_match (h : Above P M ν s u l) {w : List Point}
    (ho : w.Pairwise (fun p q => p.1 < q.1))
    (he : ∀ q, q ∈ w ↔ q.1 ≤ t ∧ q.1 ∈ Ioc s u ∧ ν {q} ≠ 0 ∧ ∃ i, large P M i q) :
    prefixAt l t = w := by
  let r : Point → Point → Prop := fun q p => q.1 < p.1
  let : Std.Antisymm r := ⟨fun _ _ h k => (lt_asymm h k).elim⟩
  let : Std.Irrefl r := ⟨fun q => lt_irrefl q.1⟩
  apply List.Pairwise.eq_of_mem_iff (r := r) (h.ord.filter _) ho
  intro q
  simp only [List.mem_filter,decide_eq_true_eq,h.mem,he,and_comm]

variable (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))
include hτ in
theorem observed_cells (H : Observations N) (P : Model D) (hM : 0 < M) (T t : ℝ≥0) :
    ∃ W : Ω → List Point, (∀ n, Measurable[F t] (fun ω => token (W ω) n)) ∧
      ∀ᵐ ω ∂μ, (W ω).Pairwise (fun p q => p.1 < q.1) ∧
        (∀ q, q ∈ W ω ↔ q.1 ≤ t ∧ q.1 ∈ Ioc (τ ω) (τ ω+T) ∧ N.N ω {q} ≠ 0 ∧
          ∃ i, large P M i q) ∧ ∀ p ∈ W ω, N.N ω {p} = 1 := by
  obtain ⟨W,hw,he⟩ := H t (upperCells P α hM t)
    (fun _ hp => by obtain ⟨_,h⟩ := mem_iUnion.mp hp; exact h.1.2)
    τ (fun ω => τ ω + T) hτ (Unified.Shift.stopping hτ T)
  refine ⟨W,hw,?_⟩
  filter_upwards [he,N.all_atoms_ge_one] with ω hh hn
  refine ⟨hh.1,fun q => ?_,hh.2.2⟩
  rw [hh.2.1]
  constructor
  · rintro ⟨hg,ht,hu⟩
    obtain ⟨i,h⟩ := mem_iUnion.mp hg
    exact ⟨h.1.2,ht,ne_of_gt (zero_lt_one.trans_le hu),i,h.2⟩
  rintro ⟨ht,hv,hq,i,hi⟩
  exact ⟨mem_iUnion.mpr ⟨i,⟨lt_of_le_of_lt bot_le hv.1,ht⟩,hi⟩,hv,hn q hq⟩

include hτ in
theorem above_exists (H : Observations N) (P : Model D) (hM : 0 < M) (T : ℝ≥0) :
    ∀ᵐ ω ∂μ, ∃ l, Above P M (N.N ω) (τ ω) (τ ω+T) l := by
  choose W _ he using fun n : ℕ => observed_cells hτ H P hM T n
  filter_upwards [ae_all_iff.mpr he] with ω hw
  obtain ⟨k,hk⟩ := exists_nat_ge (τ ω + T)
  refine ⟨W k ω,(hw k).1,fun q => ?_,(hw k).2.2⟩
  rw [(hw k).2.1]
  exact ⟨And.right,fun h => ⟨h.1.2.trans hk,h⟩⟩

def aboveRead (P : Model D) (M : ℝ) (ν : Measure Point) (s u : ℝ≥0) : List Point := by
  classical
  exact if h : ∃ l, Above P M ν s u l then h.choose else []

lemma above_read (h : ∃ l, Above P M ν s u l) :
    Above P M ν s u (aboveRead P M ν s u) := by
  rw [aboveRead,dite_eq_left h]
  exact h.choose_spec

lemma above_valid (P : Model D) (M : ℝ) (ν : Measure Point) (s u : ℝ≥0) :
    (aboveRead P M ν s u).Pairwise (fun p q => p.1 < q.1) ∧
      ∀ q ∈ aboveRead P M ν s u, q.1 ∈ Ioc s u := by
  by_cases h : ∃ l, Above P M ν s u l
  · exact ⟨(above_read h).ord,fun q hq => (((above_read h).mem q).mp hq).1⟩
  simp [aboveRead,h]


end Unified.Theory11
