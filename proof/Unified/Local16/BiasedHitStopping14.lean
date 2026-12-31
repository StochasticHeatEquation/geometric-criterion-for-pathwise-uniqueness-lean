import Unified.Local16.BiasedFirstHit14

/- The first index and the actual physical stopping time, with no default
   finite value on a miss. The construction also covers Fin 0. -/
noncomputable section
open MeasureTheory Set
open scoped NNReal
namespace SHEG14.FirstHit.BallGrid

variable {Ω : Type*} [m : MeasurableSpace Ω] {N : ℕ} {H : Fin N → Set Ω} {ω : Ω}
  {v : Fin N → ℝ≥0} {T : ℝ≥0}

theorem first_exists (h : ω ∈ hit H) : ∃ i, ω ∈ first H i :=
  mem_iUnion.mp (by rwa [first_union])

open Classical in
def κ (H : Fin N → Set Ω) (ω : Ω) : WithTop (Fin N) :=
  if h : ω ∈ hit H then ↑(first_exists h).choose else ⊤

theorem κ_eq (i : Fin N) : κ H ω = ↑i ↔ ω ∈ first H i := by
  classical
  by_cases h : ω ∈ hit H
  · rw [κ,dite_eq_left h]
    have hfirst := (first_exists h).choose_spec
    constructor
    · intro e
      rwa [← WithTop.coe_injective e]
    · intro hi
      apply congrArg WithTop.some
      by_contra e
      exact disjoint_left.mp (first_disjoint H e) hfirst hi
  · have hno : ω ∉ first H i := fun hi => h (mem_iUnion.mpr ⟨i,hi.1⟩)
    simp [κ,h,hno]

theorem κ_eq_top : κ H ω = ⊤ ↔ ω ∉ hit H := by
  classical
  by_cases h : ω ∈ hit H <;> simp [κ,h]

theorem κ_hit (H : Fin N → Set Ω) : {ω | κ H ω < ⊤} = hit H := by
  ext ω
  simp only [mem_ofPred_eq,lt_top_iff_ne_top,ne_eq,κ_eq_top,not_not]

theorem κ_min (i : Fin N) :
    κ H ω = ↑i ↔ IsLeast {j | ω ∈ H j} i := by
  rw [κ_eq]
  constructor
  · intro hi
    refine ⟨hi.1,fun j hj => le_of_not_gt fun hji =>
      hi.2 (mem_iUnion.mpr ⟨⟨j,hji⟩,hj⟩)⟩
  · intro hi
    refine ⟨hi.1,?_⟩
    intro h
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    exact j.2.not_ge (hi.2 hj)

def stopped (v : Fin N → ℝ≥0) (H : Fin N → Set Ω) (ω : Ω) : WithTop ℝ≥0 :=
  WithTop.map v (κ H ω)

theorem stopped_miss (v : Fin N → ℝ≥0) (h : ω ∉ hit H) : stopped v H ω = ⊤ := by
  simp [stopped,κ_eq_top.mpr h]

theorem stopped_le (v : Fin N → ℝ≥0) (H : Fin N → Set Ω) (s : ℝ≥0) :
    {ω | stopped v H ω ≤ ↑s} = ⋃ i : {i // v i ≤ s}, first H i.1 := by
  ext ω
  simp only [mem_ofPred_eq,mem_iUnion]
  constructor
  · intro hs
    by_cases h : ω ∈ hit H
    · obtain ⟨i,hi⟩ := first_exists h
      have htime : v i ≤ s := by simpa only [stopped,WithTop.map_coe,WithTop.coe_le_coe,(κ_eq i).mpr hi] using hs
      exact ⟨⟨i,htime⟩,hi⟩
    · rw [stopped_miss v h] at hs
      exact ((WithTop.coe_lt_top s).not_ge hs).elim
  · rintro ⟨i,hi⟩
    simpa only [stopped,WithTop.map_coe,WithTop.coe_le_coe,(κ_eq i.1).mpr hi] using i.2

variable {F : Filtration ℝ≥0 m}

theorem κ_gate (hv : Monotone v) (hH : ∀ i, MeasurableSet[F (v i)] (H i)) (i : Fin N) :
    MeasurableSet[F (v i)] {ω | κ H ω = ↑i} := by
  simp only [κ_eq,ofPred_mem_eq]
  exact first_meas hv hH i

theorem hit_at_terminal (hH : ∀ i, MeasurableSet[F (v i)] (H i)) (hvt : ∀ i, v i ≤ T) :
    MeasurableSet[F T] (hit H) :=
  MeasurableSet.iUnion fun i => F.mono (hvt i) _ (hH i)

theorem κ_miss_gate (hH : ∀ i, MeasurableSet[F (v i)] (H i)) (hvt : ∀ i, v i ≤ T) :
    MeasurableSet[F T] {ω | κ H ω = ⊤} := by
  simp only [κ_eq_top]
  exact (hit_at_terminal hH hvt).compl

theorem isStoppingTime (hv : Monotone v) (hH : ∀ i, MeasurableSet[F (v i)] (H i)) :
    IsStoppingTime F (stopped v H) := by
  intro s
  rw [stopped_le]
  exact MeasurableSet.iUnion fun i => F.mono i.2 _ (first_meas hv hH i.1)

#print axioms κ_min
#print axioms κ_eq_top
#print axioms κ_hit
#print axioms κ_gate
#print axioms κ_miss_gate
#print axioms isStoppingTime
end SHEG14.FirstHit.BallGrid
