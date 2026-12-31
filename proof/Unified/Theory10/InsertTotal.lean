import Unified.Theory10.InsertLimit

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory10
namespace Inserts
variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} {n : ℕ}
    (I : Inserts F n) {i j : Fin n} {ω : Ω} {B : ℝ≥0}

def earlier (ω : Ω) (i : Fin n) := Finset.univ.filter fun j => I.key ω j < I.key ω i

theorem mem_earlier : j ∈ I.earlier ω i ↔ I.key ω j < I.key ω i := by
  simp [earlier]

theorem prior_sum (i : Fin n) (ω : Ω) :
    I.prior i ω = ∑ j ∈ I.earlier ω i, (I.mass j ω).mass := by
  rw [earlier,Finset.sum_filter]
  rfl

def Initial (ω : Ω) (s : Finset (Fin n)) :=
  ∀ i ∈ s, ∀ j, I.key ω j < I.key ω i → j ∈ s

theorem last_earlier {s : Finset (Fin n)} (hs : I.Initial ω s) (hi : i ∈ s)
    (hm : ∀ j ∈ s, I.key ω j ≤ I.key ω i) : I.earlier ω i = s.erase i := by
  ext j
  rw [I.mem_earlier,Finset.mem_erase]
  exact ⟨fun h => ⟨fun he => h.ne (congrArg (I.key ω) he),hs i hi j h⟩,
    fun h => lt_of_le_of_ne (hm j h.2) (fun e => h.1 (I.key_inj ω e))⟩

theorem add_limit (a b B : ℝ≥0) :
    min a B + min b (B - a) = min (a+b) B := by
  rcases le_total B a with h|h
  · rw [min_eq_right h,tsub_eq_zero_of_le h,min_eq_right (show 0 ≤ b from bot_le),add_zero,
      min_eq_right (h.trans (le_add_of_nonneg_right bot_le))]
  rw [min_eq_left h]
  rcases le_total (a+b) B with he|he
  · rw [min_eq_left he,min_eq_left (le_tsub_of_add_le_left he)]
  rw [min_eq_right he,min_eq_right (tsub_le_iff_right.mpr (by rwa [add_comm])),add_tsub_cancel_of_le h]

/-- Exact conservation up to the budget on every chronological prefix,
including prefixes ending in the middle of a group of simultaneous atoms. -/
theorem prefix_total (B : ℝ≥0) (ω : Ω) (s : Finset (Fin n)) (hs : I.Initial ω s) :
    (∑ i ∈ s, ((I.limit B).mass i ω).mass) = min (∑ i ∈ s, (I.mass i ω).mass) B := by
  induction s using Finset.strongInductionOn with | _ s ih
  rcases s.eq_empty_or_nonempty with h|h
  · simp [h]
  obtain ⟨i,hi,hm⟩ := s.exists_max_image (I.key ω) h
  have hk := I.last_earlier hs hi hm
  have ht : I.Initial ω (s.erase i) := by
    rw [← hk]
    intro j hj k hkj
    exact I.mem_earlier.mpr (hkj.trans (I.mem_earlier.mp hj))
  have he : ((I.limit B).mass i ω).mass = min (I.mass i ω).mass (B - I.prior i ω) :=
    take_amount _ _
  rw [← s.sum_erase_add (fun j => ((I.limit B).mass j ω).mass) hi,
    ← s.sum_erase_add (fun j => (I.mass j ω).mass) hi,
    ih _ (Finset.erase_ssubset hi) ht,he,I.prior_sum,hk,add_limit]

theorem total (B : ℝ≥0) (ω : Ω) :
    (∑ i, ((I.limit B).mass i ω).mass) = min (∑ i, (I.mass i ω).mass) B :=
  I.prefix_total B ω _ (fun _ _ j _ => Finset.mem_univ j)

theorem budget (B : ℝ≥0) (ω : Ω) : (∑ i, ((I.limit B).mass i ω).mass) ≤ B :=
  (I.total B ω).trans_le (min_le_right _ _)

theorem remaining (B : ℝ≥0) (i : Fin n) (ω : Ω) :
    B - (I.limit B).prior i ω = B - I.prior i ω := by
  have ht : I.Initial ω (I.earlier ω i) := fun _ hj _ hk =>
    I.mem_earlier.mpr (hk.trans (I.mem_earlier.mp hj))
  rw [(I.limit B).prior_sum]
  change B - (∑ j ∈ I.earlier ω i, ((I.limit B).mass j ω).mass) = _
  rw [I.prefix_total B ω _ ht,← I.prior_sum]
  rcases le_total B (I.prior i ω) with h|h
  · rw [min_eq_right h,tsub_self,tsub_eq_zero_of_le h]
  rw [min_eq_left h]

theorem take_remaining (B : ℝ≥0) (i : Fin n) (ω : Ω) :
    (I.limit B).mass i ω = takeMass (B - (I.limit B).prior i ω) (I.mass i ω) := by
  rw [I.remaining]
  rfl

end Inserts
end Unified.Theory10
