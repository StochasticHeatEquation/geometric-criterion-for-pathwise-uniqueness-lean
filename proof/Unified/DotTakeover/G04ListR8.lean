import Unified.DotTakeover.G04RecursionR7

open MeasureTheory Set Filter Unified Unified.Stable
open SHEUnified.Group19.B50
open scoped NNReal ENNReal Topology
noncomputable section
namespace G04.Dual.Iterate.Data
open Recovery Progress SourceR2 Weights

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {j : Index} (D : MarkedPRM j P F) (b : Data)
    {n : ℕ} {ω : Ω}

def seq (D : MarkedPRM j P F) (ω : Ω) : ℕ → List Point
  | 0 => []
  | n+1 => seq D ω n ++ (b.choice D n ω).toList

open Classical in
def halt (D : MarkedPRM j P F) (ω : Ω) :=
  if h : ∃ n, b.choice D n ω = none then Nat.find h else 0

def points (D : MarkedPRM j P F) (ω : Ω) := b.seq D ω (b.halt D ω)

def limitField (D : MarkedPRM j P F) : Paths.Field Ω :=
  fun t ω y => liminf (fun n => b.stageField D n t ω y) atTop

theorem halt_spec (h : ∃ n, b.choice D n ω = none) :
    b.choice D (b.halt D ω) ω = none ∧
      ∀ i < b.halt D ω, ∃ p, b.choice D i ω = some p := by
  classical
  rw [halt,dite_eq_left h]
  refine ⟨Nat.find_spec h,?_⟩
  intro i hi
  cases e : b.choice D i ω with
  | none => exact (Nat.find_min h hi e).elim
  | some p => exact ⟨p,rfl⟩

theorem stable_none (h : b.choice D n ω = none) (k : ℕ) (hk : n ≤ k) :
    b.choice D k ω = none ∧ ∀ t y, b.stageField D k t ω y = b.stageField D n t ω y := by
  induction k,hk using Nat.le_induction with
  | base => exact ⟨h,fun _ _ => rfl⟩
  | succ k hk ih =>
    have hr : (b.run D (k+1)).r ω = ⊤ := by rw [next_eq,ih.1]; rfl
    constructor
    · cases e : b.choice D (k+1) ω with
      | none => rfl
      | some p =>
        have hx : (b.run D (k+1)).r ω < (p.1:WithTop ℝ≥0) := (b.chosen D e).1.1.2
        rw [hr] at hx
        exact (not_top_lt hx).elim
    · intro t y
      have hn : ¬ (b.run D (k+1)).r ω < (t:WithTop ℝ≥0) := by rw [hr]; exact not_top_lt
      exact Eq.trans (ite_eq_right hn) (ih.2 t y)

theorem limit_eq (h : b.choice D n ω = none) (t : ℝ≥0) (y : ℝ) :
    b.limitField D t ω y = b.stageField D n t ω y := by
  unfold limitField
  exact (liminf_congr ((eventually_ge_atTop n).mono fun k hk =>
    (b.stable_none D h k hk).2 t y)).trans (liminf_const _)

theorem order_prefix (hr : RainOK j (D.N ω))
    (h : ∀ i < n, ∃ p, b.choice D i ω = some p) :
    (b.seq D ω n).Pairwise (fun p q => p.1 < q.1) ∧
    ∀ p, p ∈ b.seq D ω n ↔
       Gate.active D (pool j b.α b.ε b.B b.T (b.stageField D n)) ω p ∧
       (p.1 : WithTop ℝ≥0) ≤ (b.run D n).r ω := by
  induction n with
  | zero =>
    refine ⟨List.Pairwise.nil, fun p => iff_of_false (List.not_mem_nil) ?_⟩
    rintro ⟨hp,ht⟩
    exact hp.1.1.1.not_ge (WithTop.coe_le_coe.mp ht)
  | succ n ih =>
    obtain ⟨p,hp⟩ := h n (Nat.lt_succ_self n)
    obtain ⟨ho,hm⟩ := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have he := b.chosen D hp
    have hrn : (b.run D n).r ω < (p.1:WithTop ℝ≥0) := he.1.1.2
    have ht : (b.run D (n+1)).r ω = (p.1:WithTop ℝ≥0) := by rw [next_eq,hp]; rfl
    have hold (q : Point) (hq : q ∈ b.seq D ω n) : q.1 < p.1 :=
      WithTop.coe_lt_coe.mp (((hm q).mp hq).2.trans_lt hrn)
    have mem (q : Point) (hq : q.1 ≤ p.1) :
        Gate.active D (pool j b.α b.ε b.B b.T (b.stageField D n)) ω q ↔
        Gate.active D (pool j b.α b.ε b.B b.T (b.stageField D (n+1))) ω q :=
      and_congr_left' (pool_iff (b.frozen D hp) hq)
    rw [seq,hp,Option.toList_some]
    refine ⟨List.pairwise_append.mpr ⟨ho,List.pairwise_singleton _ _,?_⟩,?_⟩
    · intro q hq r hr'
      rw [List.mem_singleton.mp hr']; exact hold q hq
    intro q
    rw [List.mem_append,List.mem_singleton,ht,WithTop.coe_le_coe]
    constructor
    · rintro (hq|rfl)
      · exact ⟨(mem q (hold q hq).le).mp ((hm q).mp hq).1,(hold q hq).le⟩
      · exact ⟨(mem _ le_rfl).mp ⟨he.1.1.1,he.1.2⟩,le_rfl⟩
    · rintro ⟨hq,hqp⟩
      have hh := (mem q hqp).mpr hq
      rcases le_or_gt (q.1:WithTop ℝ≥0) ((b.run D n).r ω) with hn|hn
      · exact Or.inl ((hm q).mpr ⟨hh,hn⟩)
      exact Or.inr (hr.separate q p hh.2 he.1.2
        (le_antisymm hqp (he.2 q ⟨⟨hh.1,hn⟩,hh.2⟩)))

variable [F.IsRightContinuous] [F.IsComplete P]

theorem limit_pred (hb : b.good) : Paths.PredictableField F.predictable (b.limitField D) :=
  Measurable.liminf (mδ:=F.predictable.prod inferInstance) (f:=fun n (q : (ℝ≥0 × Ω) × ℝ) => b.stageField D n q.1.1 q.1.2 q.2)
    (fun n => (b.valid_run D hb n).2)

theorem list_spec (hb : b.good) : ∀ᵐ ω ∂P,
    (b.points D ω).Pairwise (fun p q => p.1 < q.1) ∧
    exactList (D.N ω) (b.points D ω)
      (Prod.mk ω ⁻¹' pool j b.α b.ε b.B b.T (b.limitField D)) := by
  filter_upwards [rain_ok D,b.exits D hb,ae_all_iff.mpr
    (fun n => fresh_fin D hb.1 hb.2.1 (b.valid_run D hb n) b.B b.T)] with ω hr he hf
  obtain ⟨hx,hprev⟩ := b.halt_spec D he
  obtain ⟨ho,hm⟩ := b.order_prefix D hr hprev
  have hp := Gate.pick_none D hr (hf (b.halt D ω)) hx
  have eq (p : Point) : p ∈ b.points D ω ↔
      Gate.active D (pool j b.α b.ε b.B b.T (b.limitField D)) ω p := by
    rw [points,hm]
    have hu : SameTo (b.limitField D) (b.stageField D (b.halt D ω)) ω p.1 :=
      fun s _ _ => b.limit_eq D hx s
    unfold Gate.active
    rw [pool_iff hu (le_refl p.1)]
    refine and_iff_left_of_imp ?_
    intro h
    exact le_of_not_gt fun ht => hp p ⟨⟨h.1,ht⟩,h.2⟩
  refine ⟨ho,?_,eq,fun p h => hr.single p ((eq p).mp h).2⟩
  exact ho.imp fun he e => he.ne (congrArg Prod.fst e)

end G04.Dual.Iterate.Data
