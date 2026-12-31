import Unified.Theory14.Flow
import Mathlib.Data.Finset.Max

open Classical
noncomputable section
namespace Unified.Theory14

variable {M : Type*} {d : ℕ} {S : Scheme d M} {start : State d}
  {v : ℝ} {time : M → ℝ} {flow : ℝ → ℝ → State d →o State d}

/-- One deterministic path on (0,v]. The input may be infinite. Only
accepted times are enumerated. The two gap identities say how to evaluate
the path at a probe time and how to complete an empty final gap. -/
structure Path (S : Scheme d M) (start : State d) (v : ℝ) (time : M → ℝ)
    (flow : ℝ → ℝ → State d →o State d) (points : Set M) where
  state : ℝ → State d
  init : state 0 = start
  accepted : Finset M
  valid : ∀ a ∈ accepted, a ∈ points ∧ 0 < time a ∧ time a ≤ v
  advance : ∀ s a, 0 ≤ s → s < time a → time a ≤ v →
    (∀ b ∈ accepted, s < time b → time b ≤ time a → b = a) →
    state (time a) = if a ∈ points then S.step a (flow s (time a) (state s))
      else flow s (time a) (state s)
  finish : ∀ s, 0 ≤ s → s ≤ v → (∀ a ∈ accepted, time a ≤ s) →
    state v = flow s v (state s)

/-- Merge the accepted lists by repeatedly extracting the earliest
remaining time. An old input point rejected below may be accepted above. -/
theorem merge_paths {A B : Set M} (p : Path S start v time flow A)
    (q : Path S start v time flow B) (hv : 0 < v) (hab : A ⊆ B)
    (unique : Set.InjOn time B) :
    ∃ (es : List (Scheme.Event d M)) (tail : State d →o State d),
      p.state v = tail (S.run false start es) ∧ q.state v = tail (S.run true start es) := by
  let T := p.accepted ∪ q.accepted
  have good (a) (ha : a ∈ T) : a ∈ B ∧ 0 < time a ∧ time a ≤ v := by
    rcases Finset.mem_union.mp ha with h | h
    · exact ⟨hab (p.valid a h).1, (p.valid a h).2⟩
    · exact q.valid a h
  have aux (R : Finset M) (s : ℝ) (hs : 0 ≤ s) (hsv : s ≤ v)
      (remain : ∀ a, a ∈ R ↔ a ∈ T ∧ s < time a) :
      ∃ (es : List (Scheme.Event d M)) (tail : State d →o State d),
        p.state v = tail (S.run false (p.state s) es) ∧
        q.state v = tail (S.run true (q.state s) es) := by
    induction R using Finset.strongInductionOn generalizing s with
    | _ R ih =>
      by_cases hn : R.Nonempty
      · obtain ⟨a,ha,least⟩ := R.exists_min_image time hn
        obtain ⟨haT,hsa⟩ := (remain a).mp ha
        obtain ⟨haB,ha0,hav⟩ := good a haT
        have gap (b) (hb : b ∈ T) (hsb : s < time b) (hba : time b ≤ time a) : b = a :=
          unique (good b hb).1 haB (le_antisymm hba (least b ((remain b).mpr ⟨hb,hsb⟩)))
        have ep := p.advance s a hs hsa hav (fun b hb =>
          gap b (Finset.mem_union_left _ hb))
        have eq := q.advance s a hs hsa hav (fun b hb =>
          gap b (Finset.mem_union_right _ hb))
        have rest (b) : b ∈ R.erase a ↔ b ∈ T ∧ time a < time b := by
          rw [Finset.mem_erase, remain]
          constructor
          · rintro ⟨hne,hb,hsb⟩
            exact ⟨hb, lt_of_not_ge fun h => hne (gap b hb hsb h)⟩
          · rintro ⟨hb,hab'⟩
            exact ⟨fun h => (ne_of_lt hab') (congrArg time h.symm), hb, hsa.trans hab'⟩
        obtain ⟨es,tail,hp,hq⟩ := ih _ (Finset.erase_ssubset ha) (time a) ha0.le hav rest
        refine ⟨⟨flow s (time a),a,decide (a ∈ A)⟩ :: es,tail,?_,?_⟩
        · rw [ep] at hp
          simpa [Scheme.run] using hp
        · rw [eq, ite_eq_left haB] at hq
          simpa [Scheme.run] using hq
      · have done (a) (ha : a ∈ T) : time a ≤ s :=
          le_of_not_gt fun h => hn ⟨a,(remain a).mpr ⟨ha,h⟩⟩
        exact ⟨[],flow s v, p.finish s hs hsv (fun a ha => done a (Finset.mem_union_left _ ha)),
          q.finish s hs hsv (fun a ha => done a (Finset.mem_union_right _ ha))⟩
  simpa only [p.init,q.init] using aux T 0 le_rfl hv.le
    (fun a => ⟨fun ha => ⟨ha,(good a ha).2.1⟩,fun ha => ha.1⟩)

#print axioms merge_paths
end Unified.Theory14
