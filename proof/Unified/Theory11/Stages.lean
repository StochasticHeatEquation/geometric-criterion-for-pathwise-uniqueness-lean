import Unified.Theory11.LargeCut
noncomputable section
open Set Filter MeasureTheory TopologicalSpace Unified.Stable
open scoped NNReal ENNReal Topology
namespace Unified.Theory11

variable {D : Finset ℤ} {P : Model D} {M : ℝ} {s t T u : ℝ≥0}
    {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℝ≥0 m} {α : Index} {N : MarkedPRM α μ F} {X Y : Ω → Path D}
    {x y : Path D} {a b : Ω → State D} {τ r : Ω → ℝ≥0}
    {g f : Ω × Point → ℝ} {I J : ℝ≥0 → Ω → ℝ}


/-- Time zero of the array is the initial stop. Past the last mark use
the terminal time and a zero point, even for a mark exactly at the end. -/
structure Schedule (P : Model D) (N : MarkedPRM α μ F) (M : ℝ) (τ : Ω → ℝ≥0) (T : ℝ≥0) where
  time : ℕ → Ω → ℝ≥0
  point : ℕ → Ω → Point
  initial : time 0 = τ
  first : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0))
  step : ∀ n, Cut P N M (time n) (time (n+1)) (point n)
  bound : ∀ n ω, time n ω ≤ τ ω + T
  done : ∀ ω, ∃ n, time n ω = τ ω + T
  idle : ∀ n ω, time n ω = time (n+1) ω → point n ω = 0

variable (S : Schedule P N M τ T)

lemma schedule_stop (n : ℕ) :
    IsStoppingTime F (fun ω => (S.time n ω : WithTop ℝ≥0)) := by
  cases n with
  | zero => rw [S.initial]; exact S.first
  | succ n => exact (S.step n).stop

lemma schedule_mono (ω : Ω) : Monotone (fun n => S.time n ω) :=
  monotone_nat_of_le_succ fun n => (S.step n).le ω

lemma schedule_ge (n : ℕ) (ω : Ω) : τ ω ≤ S.time n ω :=
  (congrFun S.initial ω).symm.le.trans (schedule_mono S ω (Nat.zero_le n))

lemma schedule_span (n : ℕ) (ω : Ω) : S.time (n+1) ω ≤ S.time n ω + T :=
  (S.bound _ ω).trans (add_le_add_left (schedule_ge S n ω) T)

structure Stages (a : Ω → State D) where
  seed : ℕ → Ω → State D
  path : ℕ → Ω → Path D
  evolve : ∀ n, After P N (S.time n) T M (seed n) (path n)
  start : seed 0 = a
  advance : ∀ n, seed (n+1) = nextStart P M (S.time (n+1)) (S.point n) (path n)

theorem stages_exist [F.IsComplete μ] [F.IsRightContinuous] (hM : 0 < M)
    (ha : Measurable[S.first.measurableSpace] a) : Nonempty (Stages S a) := by
  let E (n : ℕ) := Σ b : Ω → State D, {Y : Ω → Path D // After P N (S.time n) T M b Y}
  have hz : ∃ X, After P N (S.time 0) T M a X := by
    rw [S.initial]
    exact after_exists S.first N P T hM ha
  let start : E 0 := ⟨a,hz.choose,hz.choose_spec⟩
  let step (n : ℕ) (v : E n) : E (n+1) :=
    let h := cut_next (S.step n) v.2.property hM
    ⟨_,h.choose,h.choose_spec.1⟩
  let V (n : ℕ) : E n := Nat.rec (motive := E) start step n
  exact ⟨⟨fun n => (V n).1,fun n => (V n).2.val,fun n => (V n).2.property,rfl,fun _ => rfl⟩⟩

variable {S} (U : Stages S a) (V : Stages S b)

theorem stages_order [F.IsComplete μ] [F.IsRightContinuous] (hM : 0 < M) :
    ∀ᵐ ω ∂μ, a ω ≤ b ω → ∀ n, ∀ t ∈ Icc (S.time n ω) (S.time (n+1) ω),
      U.path n ω t ≤ V.path n ω t ∧ (0 ≤ a ω → 0 ≤ U.path n ω t) := by
  filter_upwards [ae_all_iff.mpr fun n =>
    after_order (schedule_stop S n) hM (U.evolve n) (V.evolve n)] with ω hw hab
  have hs (n) : U.seed n ω ≤ V.seed n ω ∧ (0 ≤ a ω → 0 ≤ U.seed n ω) := by
    induction n with
    | zero => rw [U.start,V.start]; exact ⟨hab,id⟩
    | succ n ih =>
      have he := hw n ih.1 _ ⟨(S.step n).le ω,schedule_span S n ω⟩
      rw [U.advance,V.advance]
      refine ⟨raise_mono P hM _ he.1,fun h => ?_⟩
      have hz := raise_mono P hM (S.point n ω) (he.2 (ih.2 h))
      have hzero : raiseAt P M (S.point n ω) 0 = 0 := by funext i; simp [raiseAt,P.zero]
      rwa [hzero] at hz
  intro n t ht
  have h := hw n (hs n).1 t ⟨ht.1,ht.2.trans (schedule_span S n ω)⟩
  exact ⟨h.1,fun ha => h.2 ((hs n).2 ha)⟩

def pieces (U : Stages S a) : ℕ → Ω → Path D
  | 0 => U.path 0
  | n+1 => spliceAt (S.time (n+1)) (pieces U n) (U.path (n+1))

lemma pieces_regular (n : ℕ) :
    Adapted F (fun t ω => pieces U n ω t) ∧ ∀ ω, IsCadlag (pieces U n ω) := by
  induction n with
  | zero => exact ⟨(U.evolve 0).adapted,(U.evolve 0).paths⟩
  | succ n ih =>
    exact ⟨spliceAt_adapted (schedule_stop S _) ih.1 (U.evolve _).adapted,
      fun ω => spliceAt_cadlag (ih.2 ω) ((U.evolve _).paths ω) _⟩

lemma pieces_last (n : ℕ) (ω : Ω) (ht : S.time n ω ≤ t) :
    pieces U n ω t = U.path n ω t := by
  cases n with
  | zero => rfl
  | succ n => exact ite_eq_left ht

lemma pieces_before (n : ℕ) (ω : Ω) (ht : t < S.time (n+1) ω)
    (k : ℕ) (hk : n ≤ k) : pieces U k ω t = pieces U n ω t := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [pieces,spliceAt,ite_eq_right (not_le.mpr (ht.trans_le (schedule_mono S ω
      (Nat.succ_le_succ hk)))),ih]

lemma pieces_edge (hM : 0 < M) (n : ℕ) (ω : Ω) (k : ℕ) (hk : n ≤ k) :
    pieces U k ω (S.time n ω) = U.seed n ω := by
  induction k, hk using Nat.le_induction with
  | base => rw [pieces_last U n ω le_rfl,(U.evolve n).start]
  | succ k hk ih =>
    have hl : S.time n ω ≤ S.time k ω := schedule_mono S ω hk
    have hu := (S.step k).le ω
    rcases lt_or_eq_of_le (hl.trans hu) with ht|ht
    · rw [pieces,spliceAt,ite_eq_right ht.not_ge,ih]
    have he := hu.antisymm (ht.symm.le.trans hl)
    rw [pieces_last U (k+1) ω ht.ge,ht,(U.evolve _).start,U.advance,nextStart,
      S.idle _ _ he,raise_zero P hM,← ht,← pieces_last U k ω (hu.trans ht.ge),ih]


/-- Stop the joined path at the end of the requested window. The index
selected here need not be known before that end. -/
def joined (U : Stages S a) (ω : Ω) (t : ℝ≥0) :=
  pieces U (S.done ω).choose ω (min (τ ω+T) t)

lemma joined_eventual (hM : 0 < M) (ω : Ω) (k : ℕ) (hk : (S.done ω).choose ≤ k) (t : ℝ≥0) :
    pieces U k ω (min (τ ω+T) t) = joined U ω t := by
  let n := (S.done ω).choose
  have he : S.time n ω = τ ω + T := (S.done ω).choose_spec
  unfold joined
  rcases lt_or_eq_of_le (min_le_left (τ ω+T) t) with h|h
  · exact pieces_before U n ω (h.trans_le (he.ge.trans ((S.step n).le ω))) k hk
  change pieces U k ω (min (τ ω+T) t) = pieces U n ω (min (τ ω+T) t)
  rw [h,← he,pieces_edge U hM n ω k hk,pieces_edge U hM n ω n le_rfl]

lemma joined_regular (hM : 0 < M) :
    Adapted F (fun t ω => joined U ω t) ∧ ∀ ω, IsCadlag (joined U ω) := by
  refine ⟨?_,fun ω => Unified.Tail.cadlag_min ((pieces_regular U _).2 ω) _⟩
  intro t B hB
  let V (n : ℕ) (ω : Ω) := pieces U n ω (min (τ ω+T) t)
  have hm (n) : Measurable[F t] (V n) :=
    halt_adapted (pieces_regular U n).1 (pieces_regular U n).2 (Unified.Shift.stopping S.first T) t
  have he : (fun ω => joined U ω t) ⁻¹' B = ⋃ n : ℕ, ⋂ k : ℕ, ⋂ (_ : n ≤ k), V k ⁻¹' B := by
    ext ω
    simp only [mem_preimage,mem_iUnion,mem_iInter]
    constructor
    · intro h
      refine ⟨(S.done ω).choose,fun k hk => ?_⟩
      unfold V
      rwa [joined_eventual U hM ω k hk t]
    · rintro ⟨n,hn⟩
      rw [← joined_eventual U hM ω _ (le_max_right n _) t]
      exact hn _ (le_max_left ..)
  rw [he]
  let : MeasurableSpace Ω := F t
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun k =>
    MeasurableSet.iInter fun _ => hm k hB

lemma joined_edge (hM : 0 < M) (ω : Ω) (n : ℕ) :
    joined U ω (S.time n ω) = U.seed n ω := by
  rw [← joined_eventual U hM ω _ (le_max_right n _) _,min_eq_right (S.bound n ω)]
  exact pieces_edge U hM n ω _ (le_max_left ..)

lemma joined_read (hM : 0 < M) (ω : Ω) (n : ℕ)
    (ht : t ∈ Ico (S.time n ω) (S.time (n+1) ω)) : joined U ω t = U.path n ω t := by
  rw [← joined_eventual U hM ω _ (le_max_right n _) _,
    min_eq_right (ht.2.le.trans (S.bound _ ω)),pieces_before U n ω ht.2 _ (le_max_left ..),
    pieces_last U n ω ht.1]

lemma joined_site (hM : 0 < M) (ω : Ω) (n : ℕ) (ht : t ∈ Icc (τ ω) (S.time n ω)) :
    ∃ k, t ∈ Icc (S.time k ω) (S.time (k+1) ω) ∧ joined U ω t = U.path k ω t ∧
      ∀ {b : Ω → State D} (V : Stages S b), joined V ω t = V.path k ω t := by
  have edge (k : ℕ) (he : t = S.time k ω) :
      ∀ {b : Ω → State D} (W : Stages S b), joined W ω t = W.path k ω t := by
    intro b W
    rw [he,joined_edge W hM,(W.evolve k).start]
  induction n with
  | zero =>
    have he : t = S.time 0 ω := ht.2.antisymm (by rw [S.initial]; exact ht.1)
    exact ⟨0,⟨he.ge,he.le.trans ((S.step 0).le ω)⟩,edge 0 he U,edge 0 he⟩
  | succ n ih =>
    rcases le_or_gt t (S.time n ω) with h|h
    · exact ih ⟨ht.1,h⟩
    rcases ht.2.lt_or_eq with hv|hv
    · exact ⟨n,⟨h.le,hv.le⟩,joined_read U hM ω n ⟨h.le,hv⟩,
        fun W => joined_read W hM ω n ⟨h.le,hv⟩⟩
    exact ⟨n+1,⟨hv.ge,hv.le.trans ((S.step _).le ω)⟩,edge _ hv U,edge _ hv⟩

theorem joined_order [F.IsComplete μ] [F.IsRightContinuous] (hM : 0 < M) :
    ∀ᵐ ω ∂μ, a ω ≤ b ω → ∀ t ∈ Icc (τ ω) (τ ω+T),
      joined U ω t ≤ joined V ω t ∧ (0 ≤ a ω → 0 ≤ joined U ω t) := by
  filter_upwards [stages_order U V hM] with ω hw hab t ht
  obtain ⟨n,hn⟩ := S.done ω
  obtain ⟨k,hk,hu,hv⟩ := joined_site U hM ω n (show t ∈ Icc (τ ω) (S.time n ω) by rwa [hn])
  rw [hu,hv V]
  exact hw hab k _ hk

theorem joined_unique [F.IsComplete μ] [F.IsRightContinuous] (hM : 0 < M) (W : Stages S a) :
    ∀ᵐ ω ∂μ, EqOn (joined U ω) (joined W ω) (Icc (τ ω) (τ ω+T)) := by
  filter_upwards [joined_order U W hM,joined_order W U hM] with ω hu hw t ht
  exact le_antisymm (hu le_rfl t ht).1 (hw le_rfl t ht).1


end Unified.Theory11
