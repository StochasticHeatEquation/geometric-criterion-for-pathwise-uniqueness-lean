import Unified.Theory10.InsertTotal

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory10
namespace Inserts
variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} {n : ℕ}
    (I : Inserts F n) {i j : Fin n} {ω : Ω} {B : ℝ≥0}

def through (ω : Ω) (t : WithTop ℝ≥0) := Finset.univ.filter fun i => I.time i ω ≤ t

theorem mem_through {t : WithTop ℝ≥0} : i ∈ I.through ω t ↔ I.time i ω ≤ t := by
  simp [through]

def used (t : WithTop ℝ≥0) (ω : Ω) := ∑ i ∈ I.through ω t, (I.mass i ω).mass

theorem used_mono (ω : Ω) : Monotone (fun t => I.used t ω) := by
  intro t r h
  exact Finset.sum_le_sum_of_subset (fun _ hi => I.mem_through.mpr ((I.mem_through.mp hi).trans h))

theorem used_known (t : ℝ≥0) : Measurable[F t] (I.used t) := by
  have he : I.used t = fun ω => ∑ i : Fin n, if I.time i ω ≤ t then (I.mass i ω).mass else 0 := by
    funext w
    rw [used,through,Finset.sum_filter]
  rw [he]
  apply Finset.measurable_fun_sum
  intro i _
  have hs := (I.stop i).measurableSet_stopping_time_le (isStoppingTime_const F t)
  have hm := visible (I.stop i) (isStoppingTime_const F t) hs (fun _ h => h) (I.known i)
  rw [IsStoppingTime.measurableSpace_const] at hm
  convert mass_known.comp hm using 1
  funext w
  simp only [Function.comp_apply, Set.indicator, mem_ofPred_eq]
  split <;> rfl

theorem used_limit (B : ℝ≥0) (t : WithTop ℝ≥0) (ω : Ω) :
    (I.limit B).used t ω = min (I.used t ω) B := by
  refine I.prefix_total B ω (I.through ω t) ?_
  intro i hi j hj
  exact I.mem_through.mpr ((I.earlier_time hj).trans (I.mem_through.mp hi))

theorem unchanged {t : WithTop ℝ≥0} (hi : I.time i ω ≤ t) (hb : I.used t ω ≤ B) :
    (I.limit B).mass i ω = I.mass i ω := by
  apply I.limit_same
  rw [I.prior_sum]
  have hm := I.mem_through.mpr hi
  have hsub : I.earlier ω i ⊆ (I.through ω t).erase i := by
    intro j hj
    have h := I.mem_earlier.mp hj
    exact Finset.mem_erase.mpr ⟨fun e => h.ne (congrArg _ e),
      I.mem_through.mpr ((I.earlier_time h).trans hi)⟩
  refine le_trans ?_ hb
  unfold used
  rw [← (I.through ω t).sum_erase_add (fun j => (I.mass j ω).mass) hm]
  exact add_le_add_left (Finset.sum_le_sum_of_subset hsub) _

/-- First time the total through the entire simultaneous batch reaches B.
The level zero is already reached at time zero. -/
def hit (B : ℝ≥0) (ω : Ω) : WithTop ℝ≥0 :=
  if B = 0 then 0 else Finset.univ.inf fun i : Fin n =>
    if B ≤ I.used (I.time i ω) ω then I.time i ω else ⊤

theorem before_hit (B : ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    (t : WithTop ℝ≥0) < I.hit B ω ↔ I.used t ω < B := by
  unfold hit
  by_cases hz : B = 0
  · simp [hz]
    exact not_lt.mpr bot_le
  rw [ite_eq_right hz,Finset.lt_inf_iff (WithTop.coe_lt_top t)]
  constructor
  · intro h
    rcases (I.through ω t).eq_empty_or_nonempty with he|he
    · rw [used,he,Finset.sum_empty]
      exact pos_of_ne_zero hz
    obtain ⟨i,hi,hm⟩ := (I.through ω t).exists_max_image (fun j => I.time j ω) he
    have hle : I.used t ω ≤ I.used (I.time i ω) ω :=
      Finset.sum_le_sum_of_subset (fun j hj => I.mem_through.mpr (hm j hj))
    by_contra! hb
    have hu := h i (Finset.mem_univ _)
    rw [ite_eq_left (hb.trans hle)] at hu
    exact (not_lt.mpr (I.mem_through.mp hi)) hu
  intro h i _
  split
  · next hi =>
    by_contra! hle
    exact (not_le.mpr h) (hi.trans (I.used_mono ω hle))
  exact WithTop.coe_lt_top _

theorem stop_hit (B : ℝ≥0) : IsStoppingTime F (I.hit B) := by
  intro t
  have h : {ω | I.hit B ω ≤ t} = {ω | B ≤ I.used t ω} := by
    ext ω
    simp only [mem_ofPred_eq,← not_lt,I.before_hit]
  rw [h]
  exact measurableSet_le measurable_const (I.used_known t)

end Inserts
end Unified.Theory10
