import Unified.DotTakeover.EarlyWindowActualFinal

noncomputable section
open MeasureTheory Set Filter Finset ProbabilityTheory
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.Occupation

def firstSlice {Ω : Type*} (H : ℕ → Set Ω) (j : ℕ) : Set Ω :=
  {w | w∈H j ∧ ∀ i<j, w∉H i}

theorem firstSlice_unique {Ω : Type*} {H : ℕ → Set Ω} {i j : ℕ} {w : Ω}
    (hi : w ∈ firstSlice H i) (hj : w ∈ firstSlice H j) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim (hj.2 i h hi.1)
  · exact h
  · exact False.elim (hi.2 j h hj.1)

theorem firstSlice_exists {Ω : Type*} {H : ℕ → Set Ω} {n : ℕ} {w : Ω}
    (h : ∃ j ≤ n, w ∈ H j) :
    ∃ j ≤ n, w ∈ firstSlice H j := by
  classical
  have hj := Nat.find_spec (show ∃ j, j≤n ∧ w∈H j from h)
  refine ⟨Nat.find h,hj.1,hj.2,?_⟩
  intro i hi hip
  exact Nat.find_min h hi ⟨hi.le.trans hj.1,hip⟩

theorem firstSlice_meas {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {v : ℕ → ℝ≥0} (hv : Monotone v) {H : ℕ → Set Ω}
    (hm : ∀ i, MeasurableSet[F (v i)] (H i)) (j : ℕ) :
    MeasurableSet[F (v j)] (firstSlice H j) := by
  have hprev : MeasurableSet[F (v j)] {w | ∀ i<j, w∉H i} := by
    have he : {w : Ω | ∀ i<j, w∉H i} = ⋂ i : ℕ, {w | i<j → w∉H i} := by ext w; simp
    rw [he]
    apply MeasurableSet.iInter
    intro i
    by_cases h : i<j
    · simp only [h,true_implies]
      change MeasurableSet[F (v j)] (H i)ᶜ
      exact (F.mono (hv h.le) _ (hm i)).compl
    · simp [h]
  exact (hm j).inter hprev

def firstWeight {Ω : Type*} (J : ℕ) (H : ℕ → Set Ω) (W : ℕ → Ω → ℝ≥0∞) (w : Ω) :=
  ∑ j ∈ Finset.range J, (firstSlice H j).indicator (W j) w

def postHit {Ω : Type*} (J : ℕ) (H : ℕ → Set Ω) (S : ℕ → Ω → ℝ≥0∞) (w : Ω) :=
  ∑ j ∈ Finset.range J, ∑ l ∈ Finset.range J,
    if j≤l then (firstSlice H j).indicator (S l) w else 0

theorem firstWeight_hit {Ω : Type*} {J : ℕ} {H : ℕ → Set Ω} {W : ℕ → Ω → ℝ≥0∞}
    {w : Ω} {j : ℕ} (hj : j<J) (h : w∈firstSlice H j) :
    firstWeight J H W w = W j w := by
  classical
  unfold firstWeight
  rw [Finset.sum_eq_single j (fun i hi hij => indicator_of_notMem (fun h' => hij (firstSlice_unique h' h)) _) (by simp [hj]),
    indicator_of_mem h]

theorem firstWeight_miss {Ω : Type*} {J : ℕ} {H : ℕ → Set Ω} {W : ℕ → Ω → ℝ≥0∞}
    {w : Ω} (h : ∀ j<J, w∉H j) : firstWeight J H W w = 0 := by
  classical
  unfold firstWeight
  exact Finset.sum_eq_zero fun j hj => indicator_of_notMem (fun (e : w∈firstSlice H j) => h j (Finset.mem_range.mp hj) e.1) _

theorem postHit_hit {Ω : Type*} {J : ℕ} {H : ℕ → Set Ω} {S : ℕ → Ω → ℝ≥0∞}
    {w : Ω} {j : ℕ} (hj : j<J) (h : w∈firstSlice H j) :
    postHit J H S w = ∑ l ∈ Finset.range J, if j≤l then S l w else 0 := by
  classical
  unfold postHit
  rw [Finset.sum_eq_single j ?_ (by simp [hj])]
  · simp only [indicator_of_mem h]
  · intro i hi hij
    exact Finset.sum_eq_zero fun l hl => by
      rw [indicator_of_notMem (fun h' => hij (firstSlice_unique h' h))]
      split <;> rfl

theorem postHit_miss {Ω : Type*} {J : ℕ} {H : ℕ → Set Ω} {S : ℕ → Ω → ℝ≥0∞}
    {w : Ω} (h : ∀ j<J, w∉H j) : postHit J H S w = 0 := by
  classical
  unfold postHit
  exact Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun l hl => by
    rw [indicator_of_notMem (fun (e : w∈firstSlice H i) => h i (Finset.mem_range.mp hi) e.1)]
    split <;> rfl

/-- Two classes of first hits cover every nonzero observation. This is the
exact finite pathwise decomposition used in sample-upper. -/
theorem split_observations {Ω : Type*} {J : ℕ} (H₁ H₂ : ℕ → Set Ω) (S : ℕ → Ω → ℝ≥0∞)
    (cover : ∀ l<J, ∀ w, S l w ≠ 0 → w∈H₁ l ∪ H₂ l) (w : Ω) :
    (∑ l ∈ Finset.range J, S l w) ≤ postHit J H₁ S w+postHit J H₂ S w := by
  classical
  unfold postHit
  rw [show (∑ j ∈ Finset.range J, ∑ l ∈ Finset.range J, if j≤l then (firstSlice H₁ j).indicator (S l) w else 0) = (∑ l ∈ Finset.range J, ∑ j ∈ Finset.range J, if j≤l then (firstSlice H₁ j).indicator (S l) w else 0) by exact Finset.sum_comm,
    show (∑ j ∈ Finset.range J, ∑ l ∈ Finset.range J, if j≤l then (firstSlice H₂ j).indicator (S l) w else 0) = (∑ l ∈ Finset.range J, ∑ j ∈ Finset.range J, if j≤l then (firstSlice H₂ j).indicator (S l) w else 0) by exact Finset.sum_comm,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro l hl
  by_cases hs : S l w = 0
  · rw [hs]; exact zero_le
  rcases cover l (Finset.mem_range.mp hl) w hs with h|h
  · obtain ⟨j,hjl,hj⟩ := firstSlice_exists ⟨l,le_rfl,h⟩
    have hj' : j ∈ Finset.range J := Finset.mem_range.mpr (hjl.trans_lt (Finset.mem_range.mp hl))
    have hsum : S l w ≤ ∑ i ∈ Finset.range J, if i≤l then (firstSlice H₁ i).indicator (S l) w else 0 := by
      simpa only [if_pos hjl,indicator_of_mem hj] using
        (Finset.single_le_sum (f:=fun i => if i≤l then (firstSlice H₁ i).indicator (S l) w else 0)
          (fun _ _ => zero_le) hj')
    exact hsum.trans le_self_add
  · obtain ⟨j,hjl,hj⟩ := firstSlice_exists ⟨l,le_rfl,h⟩
    have hj' : j ∈ Finset.range J := Finset.mem_range.mpr (hjl.trans_lt (Finset.mem_range.mp hl))
    have hsum : S l w ≤ ∑ i ∈ Finset.range J, if i≤l then (firstSlice H₂ i).indicator (S l) w else 0 := by
      simpa only [if_pos hjl,indicator_of_mem hj] using
        (Finset.single_le_sum (f:=fun i => if i≤l then (firstSlice H₂ i).indicator (S l) w else 0)
          (fun _ _ => zero_le) hj')
    exact hsum.trans le_add_self

end Unified.DotTakeover.Occupation
#print axioms Unified.DotTakeover.Occupation.firstSlice_exists
#print axioms Unified.DotTakeover.Occupation.firstSlice_meas
#print axioms Unified.DotTakeover.Occupation.firstWeight_hit
#print axioms Unified.DotTakeover.Occupation.postHit_hit
#print axioms Unified.DotTakeover.Occupation.split_observations

