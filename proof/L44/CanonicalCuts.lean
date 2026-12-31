import L44.CutLink

/-! Canonical enlargement at the positive cuts of a plan. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.DotTakeover.L44

open Unified.Theory10 SHEUnified.R2
set_option maxHeartbeats 1200000

variable {G : Set (ℝ≥0 × ℝ)} {steps : List Stage} {T t : ℝ≥0} {z w : Stage}

def canonicalCuts (steps : List Stage) : Set ℝ≥0 :=
  {t | 0 < t ∧ ∃ z ∈ steps, z.cut = t}

def canonicalGraph (G : Set (ℝ≥0 × ℝ)) (steps : List Stage) : Set (ℝ≥0 × ℝ) :=
  {p | p ∈ G ∨ (0 < p.1 ∧ ∃ z ∈ steps, z.cut = p.1 ∧ p.2 ∈ (openInterval z.domain).V)}

theorem canonicalCuts_finite (steps : List Stage) : (canonicalCuts steps).Finite := by
  induction steps with
  | nil =>
    have he : canonicalCuts [] = ∅ := by
      ext t
      simp [canonicalCuts]
    rw [he]
    exact Set.finite_empty
  | cons z steps ih =>
    apply (ih.insert z.cut).subset
    rintro t ⟨ht,j,hj,he⟩
    rcases List.mem_cons.mp hj with hj|hj
    · subst j
      exact Or.inl he.symm
    exact Or.inr ⟨ht,j,hj,he⟩

theorem subset_canonicalGraph (G : Set (ℝ≥0 × ℝ)) (steps : List Stage) :
    G ⊆ canonicalGraph G steps :=
  fun _ hx => Or.inl hx

theorem canonicalGraph_off (ht : t ∉ canonicalCuts steps) (x : ℝ) :
    (t,x) ∈ canonicalGraph G steps ↔ (t,x) ∈ G := by
  constructor
  · rintro (hx|⟨hp,j,hj,he,_⟩)
    · exact hx
    exact (ht ⟨hp,j,hj,he⟩).elim
  exact fun hx => Or.inl hx

theorem canonicalGraph_zero (G : Set (ℝ≥0 × ℝ)) (steps : List Stage) (x : ℝ) :
    ((0 : ℝ≥0),x) ∈ canonicalGraph G steps ↔ ((0 : ℝ≥0),x) ∈ G := by
  apply canonicalGraph_off
  intro h
  exact lt_irrefl _ h.1

theorem Plan.stageInfo (hp : Plan G steps T) :
    ∀ z ∈ steps, z.cut < z.last ∧ Fits G z := by
  induction hp with
  | start => simp
  | @next r a _ hl hf ih =>
    intro j hj
    rcases List.mem_cons.mp hj with he|he
    · subst j
      exact ⟨lt_add_of_pos_right _ hl,hf⟩
    exact ih j he

theorem Plan.cut_lt_terminal (hp : Plan G steps T) (hz : z ∈ steps) : z.cut < T :=
  (hp.stageInfo z hz).1.trans_le (hp.le hz)

theorem Plan.stageSeparation (hp : Plan G steps T) :
    ∀ z ∈ steps, ∀ w ∈ steps, z = w ∨ z.last ≤ w.cut ∨ w.last ≤ z.cut := by
  induction hp with
  | start => simp
  | @next r a hp _ _ ih =>
    intro z hz w hw
    rcases List.mem_cons.mp hz with hz|hz
    · subst z
      rcases List.mem_cons.mp hw with hw|hw
      · exact Or.inl hw.symm
      exact Or.inr (Or.inr (hp.le hw))
    rcases List.mem_cons.mp hw with hw|hw
    · subst w
      exact Or.inr (Or.inl (hp.le hz))
    exact ih z hz w hw

theorem Plan.eq_of_cut_eq (hp : Plan G steps T)
    (hz : z ∈ steps) (hw : w ∈ steps) (he : z.cut = w.cut) : z = w := by
  rcases hp.stageSeparation z hz w hw with h|h|h
  · exact h
  · exact (((hp.stageInfo z hz).1.trans_le h).ne he).elim
  exact (((hp.stageInfo w hw).1.trans_le h).ne he.symm).elim

theorem Plan.canonicalNewCuts (hp : Plan G steps T) :
    NewCuts G (canonicalGraph G steps) T (canonicalCuts steps) := by
  refine ⟨canonicalCuts_finite steps,?_,subset_canonicalGraph G steps,?_⟩
  · rintro t ⟨ht,z,hz,he⟩
    subst t
    exact ⟨ht,(hp.cut_lt_terminal hz).le⟩
  intro t ht x hx
  exact (canonicalGraph_off (G := G) ht x).mp hx

theorem Plan.canonicalGraph_at_cut (hp : Plan G steps T)
    (hz : z ∈ steps) (hpos : 0 < z.cut) (x : ℝ) :
    (z.cut,x) ∈ canonicalGraph G steps ↔ x ∈ (openInterval z.domain).V := by
  constructor
  · rintro (hx|⟨_,j,hj,he,hx⟩)
    · exact (hp.stageInfo z hz).2.left x hx
    have he' : j = z := hp.eq_of_cut_eq hj hz he
    subst j
    exact hx
  intro hx
  exact Or.inr ⟨hpos,z,hz,rfl,hx⟩

theorem Plan.noCut_inside (hp : Plan G steps T)
    (hz : z ∈ steps) (ht : t ∈ Ioo z.cut z.last) : t ∉ canonicalCuts steps := by
  rintro ⟨_,w,hw,he⟩
  subst t
  rcases hp.stageSeparation z hz w hw with h|h|h
  · subst w
    exact lt_irrefl _ ht.1
  · exact not_lt_of_ge h ht.2
  exact not_lt_of_ge ((hp.stageInfo w hw).1.le.trans h) ht.1

theorem Plan.canonicalGraph_Ico (hp : Plan G steps T)
    (hz : z ∈ steps) (ht : t ∈ Ico z.cut z.last)
    (hpos : 0 < t) (x : ℝ) :
    (t,x) ∈ canonicalGraph G steps ↔ x ∈ (openInterval z.domain).V := by
  rcases ht.1.lt_or_eq with h|h
  · exact (canonicalGraph_off (G := G) (hp.noCut_inside hz ⟨h,ht.2⟩) x).trans
      ((hp.stageInfo z hz).2.inside t ⟨h,ht.2.le⟩ x)
  subst t
  exact hp.canonicalGraph_at_cut hz hpos x

theorem Plan.canonicalGraph_terminal (hp : Plan G steps T) (x : ℝ) :
    (T,x) ∈ canonicalGraph G steps ↔ (T,x) ∈ G := by
  apply canonicalGraph_off
  rintro ⟨_,z,hz,he⟩
  exact (hp.cut_lt_terminal hz).ne he

theorem Plan.canonical_survival (hp : Plan G steps T) (x : ℝ) (s : ℝ≥0) :
    Unified.Theory07.Killing.Wiener.real {w : Traj | ∀ q ≤ s, (q,x+w q) ∈ G} =
      Unified.Theory07.Killing.Wiener.real {w : Traj | ∀ q ≤ s, (q,x+w q) ∈ canonicalGraph G steps} :=
  hp.cutGraphsReal hp.canonicalNewCuts.finite hp.canonicalNewCuts.positive
    hp.canonicalNewCuts.larger hp.canonicalNewCuts.elsewhere x s

#print axioms Plan.eq_of_cut_eq
#print axioms Plan.canonicalNewCuts
#print axioms Plan.canonicalGraph_Ico
#print axioms Plan.canonicalGraph_terminal
#print axioms Plan.canonical_survival

end Unified.DotTakeover.L44
