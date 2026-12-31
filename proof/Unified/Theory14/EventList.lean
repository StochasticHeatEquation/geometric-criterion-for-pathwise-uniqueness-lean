import Unified.Theory14.Support
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort

/-! Time-ordered raw PRM points. Adapted from Theory11.Words and CapMap,
keeping both original marks and allowing any measurable finite window. -/
noncomputable section
open Set MeasureTheory TopologicalSpace Unified.Stable
open scoped NNReal ENNReal
namespace Unified.Theory14.Events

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

end Unified.Theory14.Events
