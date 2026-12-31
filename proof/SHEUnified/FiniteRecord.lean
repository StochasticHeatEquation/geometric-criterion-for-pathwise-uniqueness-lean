import Unified.Theory14.DualTime
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort
import Mathlib.Algebra.BigOperators.Fin

open MeasureTheory TopologicalSpace Set Unified.Theory14
open scoped ENNReal
noncomputable section
namespace SHEUnified

/-- A fixed standard Borel record for a finite point configuration.
Only hits of a countable base under a Borel embedding are stored. -/
abbrev WindowCode := (countableBasis ℝ) → ℕ

variable {M : Type} [MeasurableSpace M] [StandardBorelSpace M]

def timeOrdered (w : List (ℝ × M)) : Prop := w.Pairwise (fun p q => p.1 < q.1)

theorem timeOrdered_unique {w u : List (ℝ × M)} (hw : timeOrdered w) (hu : timeOrdered u)
    (h : ∀ p, p ∈ w ↔ p ∈ u) : w = u := by
  let r : ℝ × M → ℝ × M → Prop := fun p q => p.1 < q.1
  let : Std.Antisymm r := ⟨fun _ _ h g => (lt_asymm h g).elim⟩
  let : Std.Irrefl r := ⟨fun _ => lt_irrefl _⟩
  exact List.Pairwise.eq_of_mem_iff (r := r) hw hu h

theorem sort_timed_points (s : Finset (ℝ × M)) (hi : InjOn Prod.fst (↑s : Set (ℝ × M))) :
    ∃ w, timeOrdered w ∧ ∀ p, p ∈ w ↔ p ∈ s := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with he | hn
    · exact ⟨[],List.Pairwise.nil,by simp [he]⟩
    obtain ⟨p,hp,hmin⟩ := s.exists_min_image Prod.fst hn
    obtain ⟨w,hw,hm⟩ := ih (s.erase p) (Finset.erase_ssubset hp)
      (hi.mono (Finset.erase_subset p s))
    refine ⟨p :: w,List.pairwise_cons.mpr ⟨?_,hw⟩,?_⟩
    · intro q hq
      obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp ((hm q).mp hq)
      exact lt_of_le_of_ne (hmin q hmem) fun e => hne (hi hmem hp e.symm)
    · intro q
      rw [List.mem_cons,hm,Finset.mem_erase]
      by_cases h : q = p <;> simp [h,hp]

open Classical in
def windowHits (w : List (ℝ × M)) : WindowCode := fun U =>
  if ∃ p ∈ w, embeddingReal (ℝ × M) p ∈ U.val then 1 else 0

theorem windowHits_injective {w u : List (ℝ × M)} (hw : timeOrdered w) (hu : timeOrdered u)
    (h : windowHits w = windowHits u) : w = u := by
  classical
  have cover (a b : List (ℝ × M)) (eq : windowHits a = windowHits b) (p) (hp : p ∈ a) :
      p ∈ b := by
    by_contra hn
    let e := embeddingReal (ℝ × M)
    have out : e p ∈ (e '' {q | q ∈ b})ᶜ := by
      rintro ⟨q,hq,he⟩
      exact hn ((measurableEmbedding_embeddingReal (ℝ × M)).injective he ▸ hq)
    obtain ⟨U,hU,hm,hs⟩ := (isBasis_countableBasis ℝ).exists_subset_of_mem_open
      out (b.finite_toSet.image e).isClosed.isOpen_compl
    have h1 : ∃ q ∈ a, embeddingReal (ℝ × M) q ∈ U := ⟨p,hp,hm⟩
    have h2 : ¬ ∃ q ∈ b, embeddingReal (ℝ × M) q ∈ U :=
      fun ⟨q,hq,ht⟩ => hs ht (mem_image_of_mem e hq)
    have he := congrFun eq ⟨U,hU⟩
    simp [windowHits,h1,h2] at he
  exact timeOrdered_unique hw hu fun p => ⟨cover w u h p,cover u w h.symm p⟩

theorem windowHits_measurable (n : ℕ) :
    Measurable fun v : Fin n → ℝ × M => windowHits (List.ofFn v) := by
  classical
  apply measurable_pi_iff.mpr
  intro U
  have hm : MeasurableSet {v : Fin n → ℝ × M |
      ∃ p ∈ List.ofFn v, embeddingReal (ℝ × M) p ∈ U.val} := by
    simp only [List.mem_ofFn',mem_range,exists_exists_eq_and]
    rw [ofPred_exists]
    exact MeasurableSet.iUnion fun i =>
      ((measurable_embeddingReal _).comp (measurable_pi_apply i))
        (isOpen_of_mem_countableBasis U.property).measurableSet
  exact Measurable.ite hm measurable_const measurable_const

theorem timeOrdered_measurable (n : ℕ) :
    MeasurableSet {v : Fin n → ℝ × M | timeOrdered (List.ofFn v)} := by
  simp only [timeOrdered,List.pairwise_ofFn,ofPred_forall]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
  by_cases h : i < j
  · simpa [h] using measurableSet_lt (f := fun v : Fin n → ℝ × M => (v i).1)
      (g := fun v => (v j).1) (by fun_prop) (by fun_prop)
  · simp [h]

open Classical in
def readWindow (M : Type) [MeasurableSpace M] [StandardBorelSpace M]
    (z : WindowCode) : List (ℝ × M) :=
  if h : ∃ w : List (ℝ × M), timeOrdered w ∧ windowHits w = z then h.choose else []

theorem readWindow_ordered (M : Type) [MeasurableSpace M] [StandardBorelSpace M]
    (z : WindowCode) : timeOrdered (readWindow M z) := by
  unfold readWindow
  split
  · next h => exact h.choose_spec.1
  · exact List.Pairwise.nil

theorem readWindow_hits {w : List (ℝ × M)} (hw : timeOrdered w) :
    readWindow M (windowHits w) = w := by
  classical
  have he : ∃ u : List (ℝ × M), timeOrdered u ∧ windowHits u = windowHits w := ⟨w,hw,rfl⟩
  rw [readWindow,dite_eq_left he]
  exact windowHits_injective he.choose_spec.1 hw he.choose_spec.2

/-- A Borel calculation on each finite tuple gives an observable of the
record. The decoder has a specified value even at invalid records. -/
theorem readWindow_measurable {E : Type} [MeasurableSpace E] (g : List (ℝ × M) → E)
    (hg : ∀ n : ℕ, Measurable fun v : Fin n → ℝ × M => g (List.ofFn v)) :
    Measurable fun z => g (readWindow M z) := by
  classical
  have aux (B : Set E) (hb : MeasurableSet B) (hn : g [] ∉ B) :
      MeasurableSet {z | g (readWindow M z) ∈ B} := by
    have eq : {z | g (readWindow M z) ∈ B} =
        ⋃ n : ℕ, (fun v : Fin n → ℝ × M => windowHits (List.ofFn v)) ''
          ({v | timeOrdered (List.ofFn v)} ∩ {v | g (List.ofFn v) ∈ B}) := by
      ext z
      constructor
      · intro hz
        change g (readWindow M z) ∈ B at hz
        unfold readWindow at hz
        split at hz
        · next h =>
          obtain ⟨hw,he⟩ := h.choose_spec
          exact mem_iUnion.mpr ⟨_,h.choose.get,by simpa using And.intro hw hz,by simpa using he⟩
        · exact (hn hz).elim
      · intro hz
        obtain ⟨n,v,⟨hv,hb'⟩,rfl⟩ := mem_iUnion.mp hz
        change g (readWindow M (windowHits (List.ofFn v))) ∈ B
        rwa [readWindow_hits hv]
    rw [eq]
    apply MeasurableSet.iUnion
    intro n
    refine ((timeOrdered_measurable (M := M) n).inter (hg n hb)).image_of_measurable_injOn
      (windowHits_measurable n) ?_
    intro v hv w hw he
    exact List.ofFn_injective (windowHits_injective hv.1 hw.1 he)
  intro B hb
  by_cases hn : g [] ∈ B
  · exact (aux Bᶜ hb.compl (not_not.mpr hn)).of_compl
  · exact aux B hb hn

end SHEUnified
