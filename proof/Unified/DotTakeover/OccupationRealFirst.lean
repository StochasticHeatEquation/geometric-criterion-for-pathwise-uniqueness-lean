import Unified.DotTakeover.OccupationProjection
import Unified.DotTakeover.OccupationFirst
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified Unified.Local16 Finset
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.Occupation

/-- Real versions of the actual post-hit observations and first weight;
firstSlice is least hit, and on miss every term is exactly zero. -/
def postHitReal {Ω : Type*} (J : ℕ) (H G : ℕ → Set Ω)
    (S : ℕ → Ω → ℝ) (w : Ω) : ℝ :=
  ∑ j ∈ Finset.range J, ∑ l ∈ Finset.range J,
    if j≤l then (firstSlice H j∩G l).indicator (S l) w else 0

def firstWeightReal {Ω : Type*} (J : ℕ) (H : ℕ → Set Ω)
    (W : ℕ → Ω → ℝ) (w : Ω) : ℝ :=
  ∑ j ∈ Finset.range J, (firstSlice H j).indicator (W j) w

theorem firstWeightReal_hit {Ω : Type*} {J : ℕ} {H : ℕ → Set Ω} {W : ℕ → Ω → ℝ}
    {w : Ω} {j : ℕ} (hj : j<J) (h : w∈firstSlice H j) :
    firstWeightReal J H W w = W j w := by
  classical
  unfold firstWeightReal
  rw [Finset.sum_eq_single j (fun i hi hij => indicator_of_notMem (fun h' => hij (firstSlice_unique h' h)) _) (by simp [hj]),
    indicator_of_mem h]

theorem postHitReal_hit {Ω : Type*} {J : ℕ} {H G : ℕ → Set Ω} {S : ℕ → Ω → ℝ}
    {w : Ω} {j : ℕ} (hj : j<J) (h : w∈firstSlice H j) :
    postHitReal J H G S w = ∑ l ∈ Finset.range J, if j≤l then (G l).indicator (S l) w else 0 := by
  classical
  unfold postHitReal
  rw [Finset.sum_eq_single j ?_ (by simp [hj])]
  · apply Finset.sum_congr rfl
    intro l hl
    by_cases he : w∈G l
    · rw [indicator_of_mem (show w∈firstSlice H j∩G l from ⟨h,he⟩),indicator_of_mem he]
    · rw [indicator_of_notMem (show w∉firstSlice H j∩G l from fun hh => he hh.2),indicator_of_notMem he]
  · intro i hi hij
    apply Finset.sum_eq_zero
    intro l hl
    rw [indicator_of_notMem (show w∉firstSlice H i∩G l from fun hh => hij (firstSlice_unique hh.1 h))]
    split <;> rfl

theorem firstWeightReal_miss {Ω : Type*} {J : ℕ} {H : ℕ → Set Ω} {W : ℕ → Ω → ℝ}
    {w : Ω} (h : ∀ j<J, w∉H j) : firstWeightReal J H W w = 0 := by
  classical
  unfold firstWeightReal
  exact Finset.sum_eq_zero fun j hj => indicator_of_notMem (fun (e:w∈firstSlice H j) => h j (Finset.mem_range.mp hj) e.1) _

theorem postHitReal_miss {Ω : Type*} {J : ℕ} {H G : ℕ → Set Ω} {S : ℕ → Ω → ℝ}
    {w : Ω} (h : ∀ j<J, w∉H j) : postHitReal J H G S w = 0 := by
  classical
  unfold postHitReal
  exact Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun l hl => by
    rw [indicator_of_notMem (show w∉firstSlice H i∩G l from fun e => h i (Finset.mem_range.mp hi) e.1.1)]
    split <;> rfl

theorem firstWeightReal_integral {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    (J : ℕ) (H : ℕ → Set Ω) (W : ℕ → Ω → ℝ)
    (hH : ∀ j, MeasurableSet (firstSlice H j)) (iW : ∀ j, Integrable (W j) Q) :
    (∫ w, firstWeightReal J H W w ∂Q) = ∑ j ∈ Finset.range J, ∫ w in firstSlice H j, W j w ∂Q := by
  unfold firstWeightReal
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun j _ => integral_indicator (hH j)
  · exact fun j _ => (iW j).indicator (hH j)

theorem postHitReal_integral {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    (J : ℕ) (H G : ℕ → Set Ω) (S : ℕ → Ω → ℝ)
    (hH : ∀ j, MeasurableSet (firstSlice H j)) (hG : ∀ j, MeasurableSet (G j))
    (iS : ∀ j, Integrable (S j) Q) :
    (∫ w, postHitReal J H G S w ∂Q) = ∑ j ∈ Finset.range J, ∑ l ∈ Finset.range J,
      if j≤l then (∫ w in firstSlice H j∩G l, S l w ∂Q) else 0 := by
  classical
  unfold postHitReal
  have h_i (j l : ℕ) : Integrable (fun w => if j≤l then (firstSlice H j∩G l).indicator (S l) w else 0) Q := by
    split
    · exact (iS l).indicator ((hH j).inter (hG l))
    · exact integrable_zero _ _ _
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro j hj
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro l hl
      by_cases h : j≤l
      · simp only [if_pos h,integral_indicator ((hH j).inter (hG l))]
      · simp [h]
    · exact fun l _ => h_i j l
  · exact fun j _ => integrable_finsetSum _ fun l _ => h_i j l

theorem firstSlice_prob_sum {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    (J : ℕ) (H : ℕ → Set Ω) (hm : ∀ j, MeasurableSet (firstSlice H j)) :
    (∑ j ∈ Finset.range J, Q.real (firstSlice H j)) ≤ 1 := by
  classical
  let A := fun w => ∑ j ∈ Finset.range J, (firstSlice H j).indicator (fun _ => (1:ℝ)) w
  have hp (w : Ω) : A w ≤ 1 := by
    by_cases he : ∃ j<J, w∈H j
    · obtain ⟨i,hi,hit⟩ := firstSlice_exists (by
        obtain ⟨j,hj,h⟩ := he
        exact ⟨j,hj.le,h⟩)
      have hi' : i<J := by
        obtain ⟨j,hj,h⟩ := he
        obtain ⟨k,hkj,hk⟩ := firstSlice_exists ⟨j,le_rfl,h⟩
        exact (firstSlice_unique hit hk).symm ▸ hkj.trans_lt hj
      have hh := firstWeightReal_hit (W:=fun _ _ => (1:ℝ)) (J:=J) hi' hit
      exact hh.le
    · have hh := firstWeightReal_miss (W:=fun _ _ => (1:ℝ)) (J:=J) (H:=H) (w:=w) (by simpa using he)
      exact hh.trans_le zero_le_one
  have he : (∫ w, A w ∂Q) = ∑ j ∈ Finset.range J, Q.real (firstSlice H j) := by
    change (∫ w, firstWeightReal J H (fun _ _ => (1:ℝ)) w ∂Q) = _
    rw [firstWeightReal_integral J H _ hm (fun _ => integrable_const _)]
    simp
  rw [← he]
  have hi : Integrable A Q := integrable_finsetSum _ fun i _ => (integrable_const (1:ℝ)).indicator (hm i)
  simpa using integral_mono hi (integrable_const (1:ℝ)) hp

end Unified.DotTakeover.Occupation
#print axioms Unified.DotTakeover.Occupation.postHitReal_hit
#print axioms Unified.DotTakeover.Occupation.postHitReal_integral
#print axioms Unified.DotTakeover.Occupation.firstSlice_prob_sum

