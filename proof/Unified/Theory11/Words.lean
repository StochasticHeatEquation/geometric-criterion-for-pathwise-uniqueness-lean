import Unified.Theory11.Cap
import Unified.Theory11.Input
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.List.OfFn

noncomputable section
open Set Filter MeasureTheory TopologicalSpace Unified.Stable
open scoped NNReal ENNReal Topology
namespace Unified.Theory11

variable {D : Finset ℤ} {P : Model D} {ε M : ℝ} {s t T : ℝ≥0}
    {ms : List (Mark D)} {S : Finset Point} {ν : Measure Point}

abbrev Tag (D : Finset ℤ) := ℝ × ↥D × Ioi (0:ℝ)
def tag (v : Tag D) : Mark D := ⟨v.1,v.2.1,v.2.2.val,v.2.2.property⟩
def word {n : ℕ} (f : Fin n → Tag D) := List.ofFn (fun i => tag (f i))

/-- The disjoint union of the Borel spaces of fixed length words. -/
instance wordSpace (D : Finset ℤ) : MeasurableSpace (List (Mark D)) where
  MeasurableSet' A := ∀ n : ℕ, MeasurableSet ((word (D := D) (n := n)) ⁻¹' A)
  measurableSet_empty := fun _ => MeasurableSet.empty
  measurableSet_compl := fun _ h n => (h n).compl
  measurableSet_iUnion := fun f h n => by
    rw [preimage_iUnion]
    exact MeasurableSet.iUnion fun i => h i n

lemma word_meas {E : Type*} [MeasurableSpace E] {f : List (Mark D) → E}
    (h : ∀ n : ℕ, Measurable (fun v : Fin n → Tag D => f (word v))) : Measurable f :=
  fun _ ha n => h n ha

def Strict (ms : List (Mark D)) := ms.Pairwise (fun a b => a.time < b.time)

lemma strict_eq {ns : List (Mark D)} (hm : Strict ms) (hn : Strict ns)
    (he : ∀ m, m ∈ ms ↔ m ∈ ns) : ms = ns := by
  let r : Mark D → Mark D → Prop := fun a b => a.time < b.time
  let : Std.Antisymm r := ⟨fun _ _ h k => (lt_asymm h k).elim⟩
  let : Std.Irrefl r := ⟨fun a => lt_irrefl a.time⟩
  exact List.Pairwise.eq_of_mem_iff (r := r) hm hn he

abbrev Triple := ℝ × ℤ × ℝ
abbrev Tests := countableBasis Triple
def triple (m : Mark D) : Triple := (m.time,m.site.val,m.z)
def hit (ms : List (Mark D)) (B : Tests) : ℕ := by
  classical
  exact if ∃ m ∈ ms, triple m ∈ B.val then 1 else 0

lemma hit_pos (B : Tests) : hit ms B ≠ 0 ↔ ∃ m ∈ ms, triple m ∈ B.val := by
  classical
  unfold hit
  split <;> simp_all

lemma hit_ext {ns : List (Mark D)} (he : hit ms = hit ns) :
    ∀ m, m ∈ ms ↔ m ∈ ns := by
  suffices h : ∀ (a b : List (Mark D)), hit a = hit b → ∀ m ∈ a, m ∈ b from
    fun m => ⟨h _ _ he m,h _ _ he.symm m⟩
  intro a b he m hm
  have hin : Function.Injective (triple (D := D)) := by
    rintro ⟨t,i,z,h⟩ ⟨t',i',z',h'⟩
    intro h
    have ht : t = t' := congrArg Prod.fst h
    have hi : i = i' := Subtype.ext (congrArg (fun z : Triple => z.2.1) h)
    have hz : z = z' := congrArg (fun z : Triple => z.2.2) h
    subst t' i' z'
    rfl
  by_contra hn
  have hc := b.finite_toSet.image triple
  have ho : triple m ∈ (triple '' {v | v ∈ b})ᶜ := by
    rintro ⟨v,hv,heq⟩
    exact hn (hin heq ▸ hv)
  obtain ⟨U,hU,hmem,hsub⟩ := (isBasis_countableBasis Triple).exists_subset_of_mem_open
    ho hc.isClosed.isOpen_compl
  have hh : hit a ⟨U,hU⟩ ≠ 0 := (hit_pos _).mpr ⟨m,hm,hmem⟩
  rw [he] at hh
  obtain ⟨v,hv,hv'⟩ := (hit_pos _).mp hh
  exact hsub hv' ⟨v,hv,rfl⟩

lemma hit_word (n : ℕ) :
    Measurable (fun v : Fin n → Tag D => hit (word v)) := by
  classical
  apply measurable_pi_iff.mpr
  intro B
  have hm : MeasurableSet {v : Fin n → Tag D | ∃ m ∈ word v, triple m ∈ B.val} := by
    simp only [word,List.mem_ofFn',mem_range,exists_exists_eq_and]
    rw [ofPred_exists]
    apply MeasurableSet.iUnion
    intro i
    have h : Measurable (fun v : Fin n → Tag D => triple (tag (v i))) := by
      unfold tag triple
      fun_prop
    exact h (isOpen_of_mem_countableBasis B.property).measurableSet
  exact Measurable.ite hm measurable_const measurable_const

lemma strict_word (n : ℕ) :
    MeasurableSet {v : Fin n → Tag D | Strict (word v)} := by
  simp only [Strict,word,List.pairwise_ofFn,tag]
  simp only [ofPred_forall]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
  by_cases h : i < j
  · simpa [h] using measurableSet_lt (f := fun v : Fin n → Tag D => (v i).1)
      (g := fun v => (v j).1) (by fun_prop) (by fun_prop)
  · simp [h]

theorem hit_image {A : Set (List (Mark D))} (ha : MeasurableSet A) :
    MeasurableSet (hit '' ({ms | Strict ms} ∩ A)) := by
  have eq : hit '' ({ms | Strict ms} ∩ A) =
      ⋃ n : ℕ, (fun v : Fin n → Tag D => hit (word v)) ''
        ({v | Strict (word v)} ∩ (word ⁻¹' A)) := by
    ext c
    constructor
    · rintro ⟨l,hl,rfl⟩
      let f : Fin l.length → Tag D := fun i => ((l.get i).time,(l.get i).site,
        ⟨(l.get i).z,(l.get i).pos⟩)
      have hf : word f = l := List.ofFn_get l
      exact mem_iUnion.mpr ⟨_,f,by change Strict (word f) ∧ word f ∈ A; rwa [hf],
        congrArg hit hf⟩
    · intro h
      obtain ⟨n,v,hv,rfl⟩ := mem_iUnion.mp h
      exact ⟨word v,hv,rfl⟩
  rw [eq]
  apply MeasurableSet.iUnion
  intro n
  have : StandardBorelSpace (Ioi (0:ℝ)) := measurableSet_Ioi.standardBorel
  refine ((strict_word n).inter (ha n)).image_of_measurable_injOn (hit_word n) ?_
  intro v hv w hw he
  have h := List.ofFn_injective (strict_eq hv.1 hw.1 (hit_ext he))
  funext i
  exact congrArg (fun m : Mark D => ((m.time,m.site,⟨m.z,m.pos⟩) : Tag D)) (congrFun h i)


lemma read_word (P : Model D) {A : State D × ℝ → State D} (hA : Continuous A)
    (u : ℝ) (a : State D) :
    Measurable (fun l : List (Mark D) => readPath P A u l 0 a) := by
  apply word_meas
  intro n
  let fs := List.ofFn (fun i : Fin n => fun v : Fin n → Tag D => tag (v i))
  have hm : ∀ m ∈ fs, Observable m := by
    intro m h
    obtain ⟨i,rfl⟩ := (List.mem_ofFn' _ _).mp h
    unfold Observable tag
    exact ⟨by fun_prop,by fun_prop,by fun_prop⟩
  simpa only [fs,List.map_ofFn,Function.comp_def,word] using
    measurable_readPath P hA fs hm (measurable_const (a := u)) (measurable_const (a := (0:ℝ)))
      (measurable_const (a := a))

def before (t : ℝ≥0) (ms : List (Mark D)) :=
  ms.takeWhile (fun m => decide (m.time ≤ (t:ℝ)))

lemma recorded_strict (h : Recorded P ε M T s S ms) :
    Strict ms ∧ (∀ m ∈ ms, (s:ℝ) < m.time) ∧ Ordered T ms s := by
  induction h with
  | nil hs => exact ⟨.nil,by simp,hs⟩
  | @cons s S q i ms hq hb hz hs ht tail ih =>
    refine ⟨List.pairwise_cons.mpr ⟨ih.2.1,ih.1⟩,?_,?_⟩
    · intro m hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact hs
      · exact lt_trans (show (s:ℝ) < (q.1:ℝ) from hs) (ih.2.1 m hm)
    · rw [Ordered]
      exact ⟨hs.le,ih.2.2⟩

lemma recorded_before (h : Recorded P ε M T s S ms) (hst : s ≤ t) :
    Recorded P ε M t s (S.filter fun q => q.1 ≤ t) (before t ms) := by
  induction h with
  | nil hs => simpa [before] using (Recorded.nil (P := P) (ε := ε) (M := M) hst)
  | @cons s S q i ms hq hb hz hs ht tail ih =>
    by_cases hh : q.1 ≤ t
    · have hr : (actualMark i q hz).time ≤ (t:ℝ) := hh
      simp only [before,List.takeWhile_cons,hr,decide_true,ite_true]
      refine Recorded.cons (S := S.filter fun q => q.1 ≤ t) (q := q) (i := i)
        (Finset.mem_filter.mpr ⟨hq,hh⟩) ⟨⟨hb.1.1,hh⟩,hb.2⟩ hz hs ?_ ?_
      · intro p hp
        exact ht p (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hp).1,
          (Finset.mem_filter.mp (Finset.mem_erase.mp hp).2).1⟩)
      · rw [← Finset.filter_erase]
        exact ih hh
    · have hr : ¬ (actualMark i q hz).time ≤ (t:ℝ) := hh
      have he : (S.filter fun p => p.1 ≤ t) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro p hp
        obtain ⟨hp,hpt⟩ := Finset.mem_filter.mp hp
        by_cases h : p = q
        · exact hh (h ▸ hpt)
        exact hh ((ht _ (Finset.mem_erase.mpr ⟨h,hp⟩)).le.trans hpt)
      rw [he]
      simp only [before,List.takeWhile_cons,hr,decide_false,Bool.false_eq_true,ite_false]
      exact .nil hst

lemma sample_before (h : Sample P T ε M ν S) (ht : t ≤ T) :
    Sample P t ε M ν (S.filter fun q => q.1 ≤ t) := by
  refine ⟨h.support,?_,fun q hq => h.unit q (Finset.mem_filter.mp hq).1,
    h.simple.mono (fun q hq => (Finset.mem_filter.mp hq).1)⟩
  intro q
  rw [Finset.mem_filter,h.exact_mem]
  constructor
  · rintro ⟨⟨hn,i,hb⟩,hq⟩
    exact ⟨hn,i,⟨hb.1.1,hq⟩,hb.2⟩
  · rintro ⟨hn,i,hb⟩
    exact ⟨⟨hn,i,⟨hb.1.1,hb.1.2.trans ht⟩,hb.2⟩,hb.1.2⟩



lemma recorded_hit (hr : Recorded P ε M t s S ms) (B : Tests) :
    hit ms B ≠ 0 ↔ ∃ q ∈ S, ∃ i : ↥D, q ∈ box P t ε M i ∧ ((q.1:ℝ),i.val,q.2.2) ∈ B.val := by
  rw [hit_pos]
  induction hr with
  | nil => simp
  | @cons s S q i ms hq hb hz hs ht tail ih =>
    constructor
    · rintro ⟨m,hm,h⟩
      rcases List.mem_cons.mp hm with rfl|hm
      · exact ⟨q,hq,i,hb,h⟩
      obtain ⟨p,hp,hp'⟩ := ih.mp ⟨m,hm,h⟩
      exact ⟨p,Finset.mem_of_mem_erase hp,hp'⟩
    · rintro ⟨p,hp,j,hb',hj⟩
      by_cases he : p = q
      · subst p
        have : j = i := site_unique hb'.2.1 hb.2.1
        subst j
        exact ⟨_,List.mem_cons_self,hj⟩
      obtain ⟨m,hm,h⟩ := ih.mpr ⟨p,Finset.mem_erase.mpr ⟨he,hp⟩,j,hb',hj⟩
      exact ⟨m,List.mem_cons_of_mem _ hm,h⟩

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℝ≥0 m} {α : Index} {N : MarkedPRM α μ F}

def testBox (P : Model D) (α : Index) (t : ℝ≥0) (M : ℝ) (hε : 0 < ε) (B : Tests)
    (i : ↥D) : Window α where
  carrier := box P t ε M i ∩ {q | ((q.1:ℝ),i.val,q.2.2) ∈ B.val}
  measurable := (cellWindow P α t M i hε).measurable.inter
    ((show Measurable (fun q : Point => ((q.1:ℝ),i.val,q.2.2)) by fun_prop)
      (isOpen_of_mem_countableBasis B.property).measurableSet)
  finite := ne_of_lt ((measure_mono inter_subset_left).trans_lt
    (lt_top_iff_ne_top.mpr (cellWindow P α t M i hε).finite))

lemma sample_hit (hε : 0 < ε) (ha : Sample P t ε M ν S)
    (hr : Recorded P ε M t 0 S ms) (α : Index) (B : Tests) :
    hit ms B ≠ 0 ↔ ∃ i, ν (testBox P α t M hε B i).carrier ≠ 0 := by
  rw [recorded_hit hr]
  constructor
  · rintro ⟨q,hq,i,hb,hh⟩
    exact ⟨i,fun hz => ((ha.exact_mem q).mp hq).1
      (measure_mono_null (singleton_subset_iff.mpr (show q ∈ (testBox P α t M hε B i).carrier from ⟨hb,hh⟩)) hz)⟩
  · rintro ⟨i,hi⟩
    by_contra hn
    apply hi
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [ha.support] with q hq h
    exact hn ⟨q,(ha.exact_mem q).mpr ⟨hq,i,h.1⟩,i,h⟩

theorem recorded_measurable [F.IsComplete μ] (hε : 0 < ε) {L : Ω → List (Mark D)}
    (h : ∀ᵐ ω ∂μ, ∃ S, Sample P t ε M (N.N ω) S ∧ Recorded P ε M t 0 S (L ω)) :
    Measurable[F t] L := by
  classical
  let A := fun B i => testBox P α t M hε B i
  let code := fun ω B => if ∃ i, N.count (A B i) ω ≠ 0 then (1:ℕ) else 0
  have hcount (B i) : Measurable[F t] (N.count (A B i)) :=
    N.past t (A B i) (fun _ hp => hp.1.1.2)
  let count := fun B i => N.count (A B i)
  have hm : Measurable[F t] code := by
    let : MeasurableSpace Ω := F t
    apply measurable_pi_iff.mpr
    intro B
    have he : MeasurableSet {ω | ∃ i, count B i ω ≠ 0} := by
      rw [ofPred_exists]
      apply MeasurableSet.iUnion
      intro i
      exact (hcount B i) (measurableSet_singleton 0).compl
    exact Measurable.ite he measurable_const measurable_const
  have hc : ∀ᵐ ω ∂μ, hit (L ω) = code ω := by
    filter_upwards [h,ae_all_iff.mpr fun B => ae_all_iff.mpr fun i => N.version (A B i)]
      with ω hw hn
    obtain ⟨S,ha,hr⟩ := hw
    funext B
    have he := sample_hit hε ha hr α B
    change hit (L ω) B ≠ 0 ↔ ∃ i, N.N ω (A B i).carrier ≠ 0 at he
    simp only [hn,Nat.cast_ne_zero] at he
    rw [hit_pos] at he
    simp only [code,hit,he]
  intro E hE
  apply Filtration.IsComplete.measurableSet_of_ae_eq (μ := μ) (hm (hit_image hE))
  filter_upwards [h,hc] with ω hw he
  obtain ⟨S,ha,hr⟩ := hw
  have hs := (recorded_strict hr).1
  simp only [mem_preimage]
  rw [← he]
  constructor
  · exact fun hx => ⟨_,⟨hs,hx⟩,rfl⟩
  · rintro ⟨l,⟨hl,hle⟩,he⟩
    exact strict_eq hl hs (hit_ext he) ▸ hle



/-- One realization for the whole window. Bad configurations are assigned
the empty list, which keeps the deterministic reader defined everywhere. -/
structure Tape (P : Model D) (N : MarkedPRM α μ F) (ε M : ℝ) (T : ℝ≥0) where
  L : Ω → List (Mark D)
  past : ∀ t ≤ T, Measurable[F t] (fun ω => before t (L ω))
  full : Measurable[F T] L
  good : ∀ᵐ ω ∂μ, ∃ S, Sample P T ε M (N.N ω) S ∧ Recorded P ε M T 0 S (L ω)
  valid : ∀ ω, ∃ S, Recorded P ε M T 0 S (L ω)

theorem tape_exists [F.IsComplete μ] (N : MarkedPRM α μ F) (P : Model D)
    (T : ℝ≥0) (M : ℝ) (hε : 0 < ε) : Nonempty (Tape P N ε M T) := by
  classical
  let G := fun ω l => ∃ S, Sample P T ε M (N.N ω) S ∧ Recorded P ε M T 0 S l
  let L := fun ω => if h : ∃ l, G ω l then h.choose else []
  have good : ∀ᵐ ω ∂μ, G ω (L ω) := by
    filter_upwards [samples N P T M hε] with ω hw
    obtain ⟨S,ha⟩ := hw T le_rfl
    have hl := fun q hq => ((ha.exact_mem q).mp hq).2
    obtain ⟨l,hr⟩ := record hε (show 0 ≤ T from bot_le) hl ha.simple (by
      intro q hq
      obtain ⟨i,hi⟩ := hl q hq
      exact hi.1.1)
    have h : ∃ l, G ω l := ⟨l,S,ha,hr⟩
    simp only [L,dite_eq_left h]
    exact h.choose_spec
  refine ⟨L,?_,recorded_measurable hε good,good,?_⟩
  · intro t ht
    apply recorded_measurable (P := P) (N := N) (M := M) hε
    filter_upwards [good] with ω hw
    obtain ⟨S,ha,hr⟩ := hw
    exact ⟨_,sample_before ha ht,recorded_before hr bot_le⟩
  · intro ω
    unfold L
    split
    · next h =>
      obtain ⟨S,_,hr⟩ := h.choose_spec
      exact ⟨S,hr⟩
    · exact ⟨∅,.nil bot_le⟩


end Unified.Theory11
