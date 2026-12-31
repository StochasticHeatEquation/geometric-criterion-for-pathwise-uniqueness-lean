import CellInsert
import Unified.Theory11.CapMap

/-! Ordered mark decoding in the actual finite lattice scheme. -/
noncomputable section
open Set Filter MeasureTheory Topology TopologicalSpace
open scoped NNReal ENNReal
open Unified.Stable Unified.Theory11
namespace DotCM.Cells
variable {S : Finset ℤ} {M : Model S} {α : Index} {R : ℝ} {T u : ℝ≥0}
    {ms ns : List (Mark S)} {ν ρ : Measure Point}

theorem hit_sublist (h : Strict ms) (g : Strict ns)
    (hin : ∀ B, hit ms B ≠ 0 → hit ns B ≠ 0) : ms.Sublist ns := by
  classical
  have hsub : ms ⊆ ns := by
    intro p hp
    have hinj : Function.Injective (triple (D := S)) := by
      rintro ⟨t,i,z,h⟩ ⟨t',i',z',h'⟩ e
      have ht : t = t' := congrArg Prod.fst e
      have hi : i = i' := Subtype.ext (congrArg (fun z : Triple => z.2.1) e)
      have hz : z = z' := congrArg (fun z : Triple => z.2.2) e
      subst t' i' z'
      rfl
    by_contra hn
    have hc := ns.finite_toSet.image triple
    have ho : triple p ∈ (triple '' {v | v ∈ ns})ᶜ := by
      rintro ⟨v,hv,heq⟩
      exact hn (hinj heq ▸ hv)
    obtain ⟨U,hU,hmem,hsmall⟩ := (isBasis_countableBasis Triple).exists_subset_of_mem_open
      ho hc.isClosed.isOpen_compl
    obtain ⟨v,hv,hv'⟩ := (hit_pos _).mp (hin ⟨U,hU⟩ ((hit_pos _).mpr ⟨p,hp,hmem⟩))
    exact hsmall hv' ⟨v,hv,rfl⟩
  have eq : ms = ns.filter (fun m => decide (m ∈ ms)) := by
    refine strict_eq h (List.Pairwise.filter _ g) ?_
    intro m
    simp only [List.mem_filter,decide_eq_true_eq]
    exact ⟨fun hm => ⟨hsub hm,hm⟩,fun hm => hm.2⟩
  exact eq.symm ▸ (show (ns.filter (fun m => decide (m ∈ ms))).Sublist ns from List.filter_sublist)

def wordOK (S : Finset ℤ) (u : ℝ≥0) : Set (Tests → ℕ) :=
  hit '' ({l : List (Mark S) | Strict l} ∩ {l | ∀ m ∈ l, m.time ∈ Icc 0 (u:ℝ)})

theorem wordOK_meas (S : Finset ℤ) (u : ℝ≥0) : MeasurableSet (wordOK S u) := by
  apply hit_image
  intro n
  change MeasurableSet {f : Fin n → Tag S | ∀ m ∈ word f, m.time ∈ Icc 0 (u:ℝ)}
  simp only [word,List.mem_ofFn',forall_mem_range,tag,ofPred_forall]
  exact MeasurableSet.iInter fun i =>
    (show Measurable (fun f : Fin n → Tag S => (f i).1) by fun_prop) measurableSet_Icc

theorem ordered_bounds {s t : ℝ} (h : Ordered t ms s) :
    s ≤ t ∧ ∀ m ∈ ms, m.time ∈ Icc s t := by
  induction ms generalizing s with
  | nil => exact ⟨h,by simp⟩
  | cons m l ih =>
    rw [Ordered] at h
    obtain ⟨ht,hl⟩ := ih h.2
    refine ⟨h.1.trans ht,?_⟩
    intro p hp
    obtain rfl|h' := List.mem_cons.mp hp
    · exact ⟨h.1,ht⟩
    · exact ⟨h.1.trans (hl _ h').1,(hl _ h').2⟩

theorem ordered_strict {s t : ℝ} (hst : s ≤ t) (h : Strict ms)
    (hb : ∀ m ∈ ms, m.time ∈ Icc s t) : Ordered t ms s := by
  induction ms generalizing s with
  | nil => exact hst
  | cons m l ih =>
    obtain ⟨hp,hs⟩ := List.pairwise_cons.mp h
    have hm := hb m List.mem_cons_self
    refine ⟨hm.1,ih hm.2 hs ?_⟩
    intro p h
    exact ⟨(hp p h).le,(hb p (List.mem_cons_of_mem _ h)).2⟩

theorem wordOK_spec {w : Tests → ℕ} (h : w ∈ wordOK S u) :
    Strict (decode S w) ∧ Ordered u (decode S w) 0 ∧ hit (decode S w) = w := by
  obtain ⟨l,⟨hs,hb⟩,rfl⟩ := h
  rw [decode_hit hs]
  exact ⟨hs,ordered_strict u.val_nonneg hs hb,rfl⟩

variable (L : Scheme M α R T)

theorem counts_mono (h : ν ≤ ρ) (n : ℕ) (B : Tests) :
    counts L u n ν B ≠ 0 → counts L u n ρ B ≠ 0 := by
  classical
  unfold counts
  split
  · next he =>
    obtain ⟨i,hi⟩ := he
    have h' : ρ (testBox M α u R (L.q.pos n) B i).carrier ≠ 0 :=
      (lt_of_lt_of_le (bot_lt_iff_ne_bot.mpr hi) (h _)).ne'
    rw [ite_eq_left (show ∃ j, ρ (testBox M α u R (L.q.pos n) B j).carrier ≠ 0 from ⟨i,h'⟩)]
    simp
  · simp

def query (x : State S) (u : ℝ≥0) (n : ℕ) (ν : Measure Point) :=
  readPath M (L.arc n) u (decode S (counts L u n ν)) 0 x

theorem query_meas (x : State S) (u : ℝ≥0) (n : ℕ) : Measurable (query L x u n) :=
  (read_word M (L.cont n) u x).comp ((decode_measurable S).comp (counts_measurable L u n))

theorem query_mono (x : State S) (hu : u ≤ T) (n : ℕ) (h : ν ≤ ρ)
    (ha : counts L u n ν ∈ wordOK S u) (hb : counts L u n ρ ∈ wordOK S u) :
    query L x u n ν ≤ query L x u n ρ := by
  obtain ⟨sa,oa,ea⟩ := wordOK_spec ha
  obtain ⟨sb,ob,eb⟩ := wordOK_spec hb
  have hl := hit_sublist sa sb (by rw [ea,eb]; exact counts_mono L h n)
  have hc := compensation_nonneg α (L.q.pos n)
  obtain ⟨A,hA⟩ := follows_exists M (compensation α (L.q.d n)) x oa
  obtain ⟨B,hB⟩ := follows_exists M (compensation α (L.q.d n)) x ob
  have ht : (u:ℝ) - 0 ≤ (T:ℝ) := by rw [sub_zero]; exact hu
  have hm : (u:ℝ) ∈ Icc 0 (u:ℝ) := ⟨u.val_nonneg,le_rfl⟩
  unfold query
  rw [readPath_eq hc (L.solves n) oa hA ht _ hm,readPath_eq hc (L.solves n) ob hB ht _ hm]
  exact sublist_order hc hl hA hB le_rfl u hm

end DotCM.Cells
#print axioms DotCM.Cells.query_mono
