import SHEUnified.FiniteRecord
import Unified.Theory14.Interlace

open Set Unified.Theory14
open scoped NNReal

noncomputable section
namespace SHEUnified

variable {M : Type} [MeasurableSpace M] [StandardBorelSpace M] {d : ℕ} {v : ℝ} {s t : ℝ} {w : List (ℝ × M)}

/-- The identity and restart laws of a deterministic flow, used only
within the observation interval. Order preservation is in the map type. -/
structure FlowOn (v : ℝ) (F : ℝ → ℝ → State d →o State d) : Prop where
  same : ∀ t ∈ Icc 0 v, ∀ x, F t t x = x
  restart : ∀ a s t, 0 ≤ a → a ≤ s → s ≤ t → t ≤ v → ∀ x,
    F s t (F a s x) = F a t x

open Classical in
def keepTimes (P : ℝ → Prop) (w : List (ℝ × M)) := w.filter fun p => decide (P p.1)

@[simp] theorem mem_keepTimes {P : ℝ → Prop} {p : ℝ × M} :
    p ∈ keepTimes P w ↔ p ∈ w ∧ P p.1 := by
  classical
  simp [keepTimes]

theorem ordered_keepTimes (P : ℝ → Prop) (h : timeOrdered w) : timeOrdered (keepTimes P w) := by
  classical
  exact List.Pairwise.filter _ h

theorem keepTimes_twice {P Q : ℝ → Prop} (h : ∀ r, P r → Q r) (hw : timeOrdered w) :
    keepTimes P (keepTimes Q w) = keepTimes P w := by
  apply timeOrdered_unique (ordered_keepTimes _ (ordered_keepTimes _ hw)) (ordered_keepTimes _ hw)
  intro p
  rw [mem_keepTimes,mem_keepTimes,mem_keepTimes]
  exact ⟨fun x => ⟨x.1.1,x.2⟩,fun x => ⟨⟨x.1,h _ x.2⟩,x.2⟩⟩

theorem keepTimes_all {P : ℝ → Prop} (h : ∀ p ∈ w, P p.1) : keepTimes P w = w := by
  classical
  apply List.filter_eq_self.mpr
  intro p hp
  exact decide_eq_true (h p hp)

theorem keepTimes_drop_last {P : ℝ → Prop} {p : ℝ × M} (h : ¬ P p.1) :
    keepTimes P (w ++ [p]) = keepTimes P w := by
  classical
  simp [keepTimes,h]

theorem keepTimes_at_atom (hw : timeOrdered w) {p : ℝ × M} (hp : p ∈ w) :
    keepTimes (· ≤ p.1) w = keepTimes (· < p.1) w ++ [p] := by
  have last : timeOrdered (keepTimes (· < p.1) w ++ [p]) := by
    refine List.pairwise_append.mpr ⟨ordered_keepTimes _ hw,by simp,?_⟩
    intro q hq r hr
    obtain rfl := List.mem_singleton.mp hr
    exact (mem_keepTimes.mp hq).2
  have unique {a b : ℝ × M} (ha : a ∈ w) (hb : b ∈ w) (e : a.1 = b.1) : a = b := by
    by_contra hn
    letI : Std.Symm (fun x y : ℝ × M => x.1 ≠ y.1) := ⟨fun _ _ h => h.symm⟩
    have pair : w.Pairwise (fun x y => x.1 ≠ y.1) := List.Pairwise.imp (fun h => h.ne) hw
    exact pair.forall ha hb hn e
  apply timeOrdered_unique (ordered_keepTimes _ hw) last
  intro q
  simp only [mem_keepTimes,List.mem_append,List.mem_singleton]
  constructor
  · rintro ⟨hq,h⟩
    rcases h.eq_or_lt with e | e
    · exact Or.inr (unique hq hp e)
    · exact Or.inl ⟨hq,e⟩
  · rintro (⟨hq,h⟩|rfl)
    · exact ⟨hq,h.le⟩
    · exact ⟨hp,le_rfl⟩

variable (S : Scheme d (ℝ × M)) (f : State d) (F : ℝ → ℝ → State d →o State d)

open Classical in
/-- A rejected probe leaves both the last update time and its state
unchanged. Only accepted times reset the deterministic evolution. -/
def probe (a : ℝ × State d) (p : ℝ × M) : ℝ × State d :=
  let y := F a.1 p.1 a.2
  if S.accept p y then (p.1,S.update p y) else a

def replay (w : List (ℝ × M)) := w.foldl (probe S F) (0,f)

def observe (w : List (ℝ × M)) (t : ℝ) :=
  F (replay S f F w).1 t (replay S f F w).2

def replayPost (w : List (ℝ × M)) (t : ℝ) :=
  observe S f F (keepTimes (· ≤ t) w) t

def replayPre (w : List (ℝ × M)) (t : ℝ) :=
  observe S f F (keepTimes (· < t) w) t

theorem replay_last (w : List (ℝ × M)) (p : ℝ × M) :
    replay S f F (w ++ [p]) = probe S F (replay S f F w) p := by
  simp [replay,List.foldl_append]

theorem replay_stamp (w : List (ℝ × M)) {t : ℝ} (ht : 0 ≤ t)
    (hw : ∀ p ∈ w, p.1 ∈ Icc 0 t) : (replay S f F w).1 ∈ Icc 0 t := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨le_rfl,ht⟩
  | append_singleton w p ih =>
    rw [replay_last,probe]
    dsimp only
    split
    · exact hw p (by simp)
    · exact ih (fun q hq => hw q (List.mem_append_left _ hq))

/-- A suffix of rejected input points can be discarded, even though
their pre-states are computed at different times. -/
theorem replay_skip (hw : timeOrdered w) (s : ℝ)
    (silent : ∀ p ∈ w, s < p.1 → ¬ S.accept p (replayPre S f F w p.1)) :
    replay S f F w = replay S f F (keepTimes (· ≤ s) w) := by
  classical
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w p ih =>
    obtain ⟨hl,_,cross⟩ := List.pairwise_append.mp hw
    have before (q) (hq : q ∈ w) : q.1 < p.1 := cross q hq p (by simp)
    by_cases hp : p.1 ≤ s
    · rw [keepTimes_all (w := w ++ [p]) (P := (· ≤ s)) (by
        intro q hq
        rcases List.mem_append.mp hq with g | g
        · exact (before q g).le.trans hp
        · rwa [List.mem_singleton.mp g])]
    have hn := silent p (by simp) (lt_of_not_ge hp)
    have he : replayPre S f F (w ++ [p]) p.1 = observe S f F w p.1 := by
      rw [replayPre,keepTimes_drop_last (p := p) (P := (· < p.1)) (not_lt.mpr le_rfl),keepTimes_all (P := (· < p.1)) before]
    rw [he] at hn
    rw [keepTimes_drop_last (p := p) (P := (· ≤ s)) hp,replay_last]
    have reject : probe S F (replay S f F w) p = replay S f F w := by
      unfold probe
      exact ite_eq_right hn
    rw [reject]
    apply ih hl
    intro q hq hsq
    have h := silent q (List.mem_append_left _ hq) hsq
    rw [replayPre,keepTimes_drop_last (p := p) (P := (· < q.1)) (not_lt.mpr (before q hq).le)] at h
    exact h

/-- Propagation over either an open or a closed gap endpoint. -/
theorem replay_gap (flow : FlowOn v F) (hw : timeOrdered w)
    (timed : ∀ p ∈ w, p.1 ∈ Ioc 0 v) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ v)
    (Q : ℝ → Prop) (down : ∀ a, Q a → ∀ b, b < a → Q b)
    (inc : ∀ b, b ≤ s → Q b)
    (gap : ∀ p ∈ acceptedSet S v Prod.fst {p | p ∈ w} (replayPre S f F w),
      s < p.1 → Q p.1 → False) :
    observe S f F (keepTimes Q w) t = F s t (replayPost S f F w s) := by
  have h := replay_skip S f F (ordered_keepTimes Q hw) s (by
    intro p hp hsp ha
    obtain ⟨hm,hq⟩ := mem_keepTimes.mp hp
    rw [replayPre,keepTimes_twice (P := (· < p.1)) (Q := Q) (down _ hq) hw] at ha
    exact gap p ⟨hm,(timed p hm).1,(timed p hm).2,ha⟩ hsp hq)
  rw [keepTimes_twice (P := (· ≤ s)) (Q := Q) inc hw] at h
  have bound := replay_stamp S f F (keepTimes (· ≤ s) w) hs (by
    intro p hp
    obtain ⟨hm,hle⟩ := mem_keepTimes.mp hp
    exact ⟨(timed p hm).1.le,hle⟩)
  unfold replayPost observe
  rw [h]
  exact (flow.restart _ s t bound.1 bound.2 hst ht _).symm

/-- Actual acceptance is tested against the left state, and the update
is included when its time equals the terminal observation time. -/
theorem replay_interlaces (flow : FlowOn v F) (hv : 0 < v) (hw : timeOrdered w)
    (timed : ∀ p ∈ w, p.1 ∈ Ioc 0 v) :
    Interlaces S f v Prod.fst F {p | p ∈ w} (replayPost S f F w) (replayPre S f F w) ∧
      (acceptedSet S v Prod.fst {p | p ∈ w} (replayPre S f F w)).Finite := by
  classical
  refine ⟨⟨?_,?_,?_,?_⟩,w.finite_toSet.subset (fun _ h => h.1)⟩
  · have empty : keepTimes (· ≤ 0) w = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro p hp
      obtain ⟨hm,hle⟩ := mem_keepTimes.mp hp
      exact (timed p hm).1.not_ge hle
    rw [replayPost,empty]
    exact flow.same 0 ⟨le_rfl,hv.le⟩ f
  · intro s p _ hs hsp hp gap
    exact replay_gap S f F flow hw timed hs hsp.le hp (· < p.1)
      (fun _ ha _ hb => hb.trans ha) (fun _ h => h.trans_lt hsp) gap
  · intro p hp
    have mem : p ∈ w := hp.1
    have ok : S.accept p (observe S f F (keepTimes (· < p.1) w) p.1) := hp.2.2.2
    have h : probe S F (replay S f F (keepTimes (· < p.1) w)) p =
        (p.1,S.update p (replayPre S f F w p.1)) := by
      unfold probe
      exact ite_eq_left ok
    rw [replayPost,keepTimes_at_atom hw mem,observe,replay_last,h]
    exact flow.same _ ⟨(timed p mem).1.le,(timed p mem).2⟩ _
  · intro s t hs hst ht gap
    exact replay_gap S f F flow hw timed hs hst ht (· ≤ t)
      (fun _ ha _ hb => hb.le.trans ha) (fun _ h => h.trans hst) gap

theorem replay_terminal (hw : ∀ p ∈ w, p.1 ∈ Ioc 0 v) :
    replayPost S f F w v = observe S f F w v := by
  rw [replayPost,keepTimes_all (w := w) (P := (· ≤ v)) (fun p h => (hw p h).2)]

end SHEUnified
