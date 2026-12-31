import Unified.Theory11.Simple
import Unified.Theory11.Observations
import SheTheorem.StoppedField
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort

/-! The raw-list decoder, count reader and list operations below reuse Theory14.Events
(EventList, EventMeasure, EventCounts, EventFilter, EventStop, EventPast at 85cd276db).
Only vectors of points enter the measurable image theorem. The space of outcomes
enters via counts and predictable tests alone, with no descriptive-set assumption. -/
noncomputable section
open Set MeasureTheory TopologicalSpace Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal
namespace Unified.Theory11
namespace Raw14

scoped instance listSpace : MeasurableSpace (List Point) where
  MeasurableSet' A := ∀ n : ℕ, MeasurableSet ((fun v : Fin n → Point => List.ofFn v) ⁻¹' A)
  measurableSet_empty := fun _ => MeasurableSet.empty
  measurableSet_compl := fun _ h n => (h n).compl
  measurableSet_iUnion := fun f h n => by
    rw [preimage_iUnion]
    exact MeasurableSet.iUnion fun i => h i n

variable {l k : List Point}
def Ordered (l : List Point) := l.Pairwise (fun p q => p.1 < q.1)

theorem Ordered.unique (hl : Ordered l) (hk : Ordered k)
    (h : ∀ p, p ∈ l ↔ p ∈ k) : l = k := by
  let r : Point → Point → Prop := fun p q => p.1 < q.1
  let : Std.Antisymm r := ⟨fun _ _ h g => (lt_asymm h g).elim⟩
  let : Std.Irrefl r := ⟨fun p => lt_irrefl p.1⟩
  exact List.Pairwise.eq_of_mem_iff (r := r) hl hk h

theorem Ordered.nodup (hl : Ordered l) : l.Nodup :=
  List.Pairwise.imp (fun h e => (ne_of_lt h) (congrArg Prod.fst e)) hl

theorem sorted_exists (s : Finset Point) (hi : InjOn Prod.fst (↑s : Set Point)) :
    ∃ l, Ordered l ∧ ∀ p, p ∈ l ↔ p ∈ s := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with he | hn
    · exact ⟨[],List.Pairwise.nil,by simp [he]⟩
    obtain ⟨p,hp,hmin⟩ := s.exists_min_image Prod.fst hn
    obtain ⟨l,hl,hm⟩ := ih (s.erase p) (Finset.erase_ssubset hp)
      (hi.mono (Finset.erase_subset p s))
    refine ⟨p :: l,List.pairwise_cons.mpr ⟨?_,hl⟩,?_⟩
    · intro q hq
      obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp ((hm q).mp hq)
      exact lt_of_le_of_ne (hmin q hmem) fun e => hne (hi hmem hp e.symm)
    · intro q
      rw [List.mem_cons,hm,Finset.mem_erase]
      by_cases h : q = p <;> simp [h,hp]

abbrev Tests := countableBasis Point

open Classical in
def hit (l : List Point) (U : Tests) : ℕ := if ∃ p ∈ l, p ∈ U.val then 1 else 0

theorem hit_ext (e : hit l = hit k) : ∀ p, p ∈ l ↔ p ∈ k := by
  classical
  suffices h : ∀ (a b : List Point), hit a = hit b → ∀ p ∈ a, p ∈ b from
    fun p => ⟨h _ _ e p,h _ _ e.symm p⟩
  intro a b he p hp
  by_contra hn
  obtain ⟨U,hU,hmem,hsub⟩ := (isBasis_countableBasis Point).exists_subset_of_mem_open
    (show p ∈ {q | q ∈ b}ᶜ from hn) b.finite_toSet.isClosed.isOpen_compl
  have h1 : ∃ q ∈ a, q ∈ U := ⟨p,hp,hmem⟩
  have h2 : ¬ ∃ q ∈ b, q ∈ U := fun ⟨_,h,g⟩ => hsub g h
  have := congrFun he ⟨U,hU⟩
  simp [hit,h1,h2] at this

theorem hit_meas (n : ℕ) : Measurable (fun v : Fin n → Point => hit (List.ofFn v)) := by
  classical
  apply measurable_pi_iff.mpr
  intro U
  have hm : MeasurableSet {v : Fin n → Point | ∃ p ∈ List.ofFn v, p ∈ U.val} := by
    simp only [List.mem_ofFn',mem_range,exists_exists_eq_and]
    rw [ofPred_exists]
    exact MeasurableSet.iUnion fun i =>
      (measurable_pi_apply i) (isOpen_of_mem_countableBasis U.property).measurableSet
  exact Measurable.ite hm measurable_const measurable_const

theorem ordered_meas (n : ℕ) :
    MeasurableSet {v : Fin n → Point | Ordered (List.ofFn v)} := by
  simp only [Ordered,List.pairwise_ofFn,ofPred_forall]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
  by_cases h : i < j
  · simpa [h] using measurableSet_lt (f := fun v : Fin n → Point => (v i).1)
      (g := fun v => (v j).1) (by fun_prop) (by fun_prop)
  · simp [h]

theorem hit_image {A : Set (List Point)} (ha : MeasurableSet A) :
    MeasurableSet (hit '' ({l | Ordered l} ∩ A)) := by
  have eq : hit '' ({l | Ordered l} ∩ A) =
      ⋃ n : ℕ, (fun v : Fin n → Point => hit (List.ofFn v)) ''
        ({v | Ordered (List.ofFn v)} ∩ (List.ofFn ⁻¹' A)) := by
    ext c
    constructor
    · rintro ⟨l,hl,rfl⟩
      exact mem_iUnion.mpr ⟨_,l.get,by simpa using hl,by simp⟩
    · intro h
      obtain ⟨n,v,hv,rfl⟩ := mem_iUnion.mp h
      exact ⟨List.ofFn v,hv,rfl⟩
  rw [eq]
  apply MeasurableSet.iUnion
  intro n
  refine ((ordered_meas n).inter (ha n)).image_of_measurable_injOn (hit_meas n) ?_
  intro v hv w hw he
  exact List.ofFn_injective (Ordered.unique hv.1 hw.1 (hit_ext he))

open Classical in
def decode (c : Tests → ℕ) : List Point :=
  if h : ∃ l, Ordered l ∧ hit l = c then h.choose else []

theorem decode_hit (h : Ordered l) : decode (hit l) = l := by
  classical
  have he : ∃ k, Ordered k ∧ hit k = hit l := ⟨l,h,rfl⟩
  rw [decode,dite_eq_left he]
  exact Ordered.unique he.choose_spec.1 h (hit_ext he.choose_spec.2)

theorem decode_meas : Measurable decode := by
  classical
  intro E hE
  have h (A : Set (List Point)) (ha : MeasurableSet A) (hn : [] ∉ A) :
      MeasurableSet (decode ⁻¹' A) := by
    have he : decode ⁻¹' A = hit '' ({l | Ordered l} ∩ A) := by
      ext c
      constructor
      · intro hc
        change decode c ∈ A at hc
        unfold decode at hc
        split at hc
        · next hv => exact ⟨_,⟨hv.choose_spec.1,hc⟩,hv.choose_spec.2⟩
        · exact (hn hc).elim
      · rintro ⟨l,⟨hl,he⟩,rfl⟩
        simpa only [mem_preimage,decode_hit hl] using he
    rw [he]
    exact hit_image ha
  by_cases he : [] ∈ E
  · exact (h Eᶜ hE.compl (not_not.mpr he)).of_compl
  · exact h E hE he

variable {μ : Measure Point} {A : Set Point} {l : List Point}

/-- The list gives unit atoms in the window and carries the entire restricted measure. -/
structure Records (μ : Measure Point) (A : Set Point) (l : List Point) : Prop where
  ordered : Ordered l
  mem : ∀ p, p ∈ l ↔ p ∈ A ∧ 1 ≤ μ {p}
  unit : ∀ p ∈ l, μ {p} = 1
  support : ∀ᵐ p ∂μ, p ∈ A → 1 ≤ μ {p}

open Classical in
def read (μ : Measure Point) (A : Set Point) :=
  decode (fun U => if μ (U.val ∩ A) ≠ 0 then 1 else 0)

theorem Records.read_eq (h : Records μ A l) : read μ A = l := by
  classical
  have hh (U : Tests) : μ (U.val ∩ A) ≠ 0 ↔ ∃ p ∈ l, p ∈ U.val := by
    constructor
    · intro hn
      by_contra bad
      apply hn
      apply measure_eq_zero_iff_ae_notMem.mpr
      filter_upwards [h.support] with p hp hm
      exact bad ⟨p,(h.mem p).mpr ⟨hm.2,hp hm.2⟩,hm.1⟩
    · rintro ⟨p,hp,hu⟩ hz
      have h0 := measure_mono_null (singleton_subset_iff.mpr
        (show p ∈ U.val ∩ A from ⟨hu,((h.mem p).mp hp).1⟩)) hz
      rw [h.unit p hp] at h0
      exact one_ne_zero h0
  exact (congrArg decode (show (fun U : Tests => if μ (U.val ∩ A) ≠ 0 then 1 else 0) =
    hit l by funext U; simp [hit,hh])).trans (decode_hit h.ordered)

section
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {L : Ω → List Point}

theorem measurable_list {V : Type*} [MeasurableSpace V] {f : List Point → V}
    (h : ∀ n : ℕ, Measurable (fun v : Fin n → Point => f (List.ofFn v))) : Measurable f :=
  fun _ hs n => h n hs

theorem length_meas : Measurable (List.length (α := Point)) :=
  measurable_list fun n => by simp only [List.length_ofFn]; exact measurable_const

def nth (i : ℕ) (l : List Point) : Point := l[i]?.getD 0

theorem nth_meas (i : ℕ) : Measurable (nth i) := by
  apply measurable_list
  intro n
  by_cases h : i < n
  · simp only [nth,List.getElem?_ofFn,h,dite_eq_left,Option.getD_some]
    exact measurable_pi_apply _
  · simp only [nth,List.getElem?_ofFn,h]
    exact measurable_const

/-- A measurable random word can be passed to any jointly measurable
operation on each fixed-length stratum. -/
theorem apply_meas (hL : Measurable L) {f : Ω → List Point → E}
    (hf : ∀ n : ℕ, Measurable (fun z : Ω × (Fin n → Point) => f z.1 (List.ofFn z.2))) :
    Measurable (fun ω => f ω (L ω)) := by
  let v (n : ℕ) (ω : Ω) (i : Fin n) := nth i.val (L ω)
  have hv (n : ℕ) : Measurable (v n) :=
    measurable_pi_iff.mpr fun i => (nth_meas i.val).comp hL
  have he (ω : Ω) (n : ℕ) (h : (L ω).length = n) : List.ofFn (v n ω) = L ω := by
    subst n
    have e : v (L ω).length ω = (L ω).get := by
      funext i
      simp [v,nth]
    rw [e,List.ofFn_get]
  intro S hS
  have e : (fun ω => f ω (L ω)) ⁻¹' S =
      ⋃ n : ℕ, {ω | (L ω).length = n} ∩
        {ω | f ω (List.ofFn (v n ω)) ∈ S} := by
    ext ω
    simp only [mem_preimage,mem_iUnion,mem_inter_iff,mem_ofPred_eq]
    exact ⟨fun h => ⟨_,rfl,by rwa [he ω _ rfl]⟩,
      fun ⟨n,h,g⟩ => by rwa [he ω n h] at g⟩
  rw [e]
  exact MeasurableSet.iUnion fun n =>
    (measurableSet_eq_fun (length_meas.comp hL) measurable_const).inter
      (((hf n).comp (measurable_id.prodMk (hv n))) hS)

theorem cons_meas {p : Ω → Point} (hp : Measurable p) (hL : Measurable L) :
    Measurable (fun ω => p ω :: L ω) := by
  apply apply_meas (f := fun ω l => p ω :: l) hL
  intro n
  let v (z : Ω × (Fin n → Point)) : Fin (n+1) → Point := Fin.cons (p z.1) z.2
  have hv : Measurable v := by
    apply measurable_pi_iff.mpr
    intro i
    cases i using Fin.cases <;> simp [v] <;> fun_prop
  have hw : Measurable (fun w : Fin (n+1) → Point => List.ofFn w) := fun _ h => h _
  simpa [Function.comp_def,v,List.ofFn_succ] using hw.comp hv

open Classical in
def select (Q : Set Point) (l : List Point) := l.filter (fun p => decide (p ∈ Q))

theorem select_meas (hL : Measurable L) {Q : Ω → Set Point}
    (hQ : MeasurableSet {z : Ω × Point | z.2 ∈ Q z.1}) :
    Measurable (fun ω => select (Q ω) (L ω)) := by
  classical
  apply apply_meas (f := fun ω => select (Q ω)) hL
  intro n
  induction n with
  | zero => simp only [List.ofFn_zero,select,List.filter_nil]; exact measurable_const
  | succ n ih =>
    let V := Ω × (Fin (n+1) → Point)
    have h0 : Measurable (fun z : V => z.2 0) := by unfold V; fun_prop
    have h1 : Measurable (fun z : V => (z.1,fun i : Fin n => z.2 i.succ)) := by
      unfold V; fun_prop
    have ht := ih.comp h1
    have hq : MeasurableSet {z : V | z.2 0 ∈ Q z.1} := (measurable_fst.prodMk h0) hQ
    simpa only [select,List.ofFn_succ,List.filter_cons,decide_eq_true_eq,Function.comp_def]
      using Measurable.ite hq (cons_meas h0 ht) ht

theorem Records.select {μ : Measure Point} {A : Set Point} {l : List Point}
    (h : Records μ A l) (Q : Set Point) : Records μ (A ∩ Q) (Raw14.select Q l) := by
  classical
  refine ⟨List.Pairwise.filter _ h.ordered,?_,?_,?_⟩
  · intro p
    simp only [Raw14.select,List.mem_filter,decide_eq_true_eq,h.mem,mem_inter_iff]
    tauto
  · exact fun p hp => h.unit p (List.mem_filter.mp hp).1
  · filter_upwards [h.support] with p hp hm using hp hm.1

end

section
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Index} (D : MarkedPRM a P F) (A : Window a)

def cut (U : Tests) : Window a :=
  ⟨U.val ∩ A.carrier,(isOpen_of_mem_countableBasis U.property).measurableSet.inter A.measurable,
    ne_top_of_le_ne_top A.finite (measure_mono inter_subset_right)⟩

/-- Using actual natural count versions avoids completing the past sigma-field. -/
def counted (ω : Ω) : List Point :=
  decode (fun U => if D.count (cut A U) ω ≠ 0 then 1 else 0)

omit m in
theorem counted_meas {s : MeasurableSpace Ω} {f : Tests → Ω → ℕ}
    (h : ∀ U, Measurable[s] (f U)) :
    Measurable[s] (fun ω => decode (fun U => if f U ω ≠ 0 then 1 else 0)) := by
  apply decode_meas.comp
  apply measurable_pi_iff.mpr
  intro U
  exact Measurable.ite (measurableSet_eq_fun (h U) measurable_const).compl
    measurable_const measurable_const

theorem counted_eq : counted D A =ᵐ[P] fun ω => read (D.N ω) A.carrier := by
  filter_upwards [ae_all_iff.mpr (fun U => D.version (cut A U))] with ω h
  apply congrArg decode
  funext U
  have hu : D.N ω (U.val ∩ A.carrier) = (D.count (cut A U) ω : ℝ≥0∞) := h U
  simp [hu]

theorem counted_past (t : ℝ≥0) (ht : ∀ p ∈ A.carrier, p.1 ≤ t) :
    Measurable[F t] (counted D A) :=
  counted_meas (f := fun U => D.count (cut A U)) fun _ => D.past t _ fun p hp => ht p hp.2

end

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Index} {σ τ : Ω → WithTop ℝ≥0}
def interval (σ τ : Ω → WithTop ℝ≥0) : Set (ℝ≥0 × Ω) :=
  {q | (q.1 : WithTop ℝ≥0) ∈ Ioc (σ q.2) (τ q.2)}

theorem interval_pred (hs : IsStoppingTime F σ) (ht : IsStoppingTime F τ) :
    MeasurableSet[F.predictable] (interval σ τ) := by
  have he : interval σ τ =
      {q : ℝ≥0 × Ω | 0 < q.1 ∧ (q.1 : WithTop ℝ≥0) ≤ τ q.2} \
      {q : ℝ≥0 × Ω | 0 < q.1 ∧ (q.1 : WithTop ℝ≥0) ≤ σ q.2} := by
    ext ⟨s,ω⟩
    simp only [interval,mem_ofPred_eq,mem_Ioc,mem_sdiff]
    constructor
    · rintro ⟨h,g⟩
      have hp : (↑(0 : ℝ≥0) : WithTop ℝ≥0) < s := lt_of_le_of_lt bot_le h
      exact ⟨⟨WithTop.coe_lt_coe.mp hp,g⟩,fun b => h.not_ge b.2⟩
    · rintro ⟨⟨hp,h⟩,g⟩
      exact ⟨lt_of_not_ge (fun e => g ⟨hp,e⟩),h⟩
  rw [he]
  exact (SheTheorem.predictable_stochasticInterval ht).diff
    (SheTheorem.predictable_stochasticInterval hs)


/-- Use the existing universe-polymorphic atom and time simplicity results. -/
theorem records_ae (D : MarkedPRM a P F) (A : Window a) :
    ∀ᵐ ω ∂P, Records (D.N ω) A.carrier (read (D.N ω) A.carrier) := by
  classical
  have hz := D.N_null_of_intensity_null (measurableSet_eq_fun measurable_fst measurable_const)
    (time_fibre_null a 0)
  filter_upwards [time_simple D,time_inj D MeasurableEmbedding.id,D.all_atoms_ge_one,
    D.atomic_support,D.version A,hz] with ω ht hi hu ha hc h0
  have hf := finite_atoms hu MeasurableEmbedding.id A.carrier (D.count A ω) (by
    rw [image_id]; exact hc)
  obtain ⟨l,hl,hm⟩ := sorted_exists hf.toFinset (by
    intro x hx y hy he
    exact hi (hf.mem_toFinset.mp hx).1 (hf.mem_toFinset.mp hy).1 (congrArg NNReal.toReal he))
  have hr : Records (D.N ω) A.carrier l := by
    have mem (p : Point) : p ∈ l ↔ p ∈ A.carrier ∧ 1 ≤ D.N ω {p} := by
      rw [hm,hf.mem_toFinset]
      exact ⟨fun h => ⟨h.2,hu _ h.1⟩,fun h => ⟨(zero_lt_one.trans_le h.2).ne',h.1⟩⟩
    refine ⟨hl,mem,?_,?_⟩
    · intro p hp
      have h := ((mem p).mp hp).2
      have hpos : 0 < p.1 := pos_of_ne_zero fun he =>
        (zero_lt_one.trans_le h).ne' (measure_mono_null (singleton_subset_iff.mpr he) h0)
      exact le_antisymm ((measure_mono (singleton_subset_iff.mpr rfl)).trans (ht _ hpos)) h
    · filter_upwards [ha] with p hp _ using hu p hp
  rw [hr.read_eq]
  exact hr

end Raw14
open Raw14 in
/-- Specialize the stopped reader to the full mark set. Truncation of the test
clock never changes the answer inside the window. -/
theorem observations14 {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℝ≥0 m} {α : Index} (N : MarkedPRM α μ F) : Observations N := by
  intro t A ha σ ρ hs hr
  let Q (ω : Ω) := {p : Point | min p.1 t ∈ Ioc (σ ω) (ρ ω)}
  let W (ω : Ω) := Raw14.select (Q ω) (counted N A ω)
  have hw : Measurable[F t] W := by
    have hc := counted_past N A t ha
    have hg := interval_pred hs hr
    let : MeasurableSpace Ω := F t
    let c (p : Ω × Point) : Iic t := ⟨min p.2.1 t,min_le_right p.2.1 t⟩
    have hm : Measurable c := (measurable_snd.fst.min measurable_const).subtype_mk
    have hu := (measurable_inclusion_predictable (𝓕 := F) (i := t)).comp
      (hm.prodMk measurable_fst)
    apply select_meas hc
    simpa only [preimage,Raw14.interval,mem_ofPred_eq,mem_Ioc,WithTop.coe_lt_coe,
      WithTop.coe_le_coe,c,Function.comp_def,Q] using hu hg
  refine ⟨W,fun n => (nth_meas n).comp hw,?_⟩
  filter_upwards [counted_eq N A,records_ae N A] with ω he hh
  unfold W
  rw [he]
  have h := hh.select (Q ω)
  refine ⟨h.ordered,fun p => ?_,h.unit⟩
  rw [h.mem]
  by_cases hp : p ∈ A.carrier
  · simp only [mem_inter_iff,Q,mem_ofPred_eq,min_eq_left (ha p hp),and_assoc]
  · simp [hp]

end Unified.Theory11
