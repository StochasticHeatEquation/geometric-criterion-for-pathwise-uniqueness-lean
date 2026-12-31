import Unified.DotTakeover.OccupationFinal
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.SampleUpper
open Unified.DotTakeover.Occupation

def smallClass {Ω : Type*} (W : ℕ → Ω → ℝ) (K : ℝ) (j : ℕ) : Set Ω := {w | W j w ≤ K}
def largeClass {Ω : Type*} (W : ℕ → Ω → ℝ) (K : ℝ) (j : ℕ) : Set Ω := {w | K < W j w}

theorem two_class_cover {Ω : Type*} (J : ℕ) (G : ℕ → Set Ω) (S W : ℕ → Ω → ℝ)
    (K : ℝ) (hS : ∀ j w, 0≤S j w) (w : Ω) :
    (∑ l ∈ Finset.range J, (G l).indicator (S l) w) ≤
      postHitReal J (fun j => G j∩smallClass W K j) G S w+
      postHitReal J (fun j => G j∩largeClass W K j) G S w := by
  classical
  let H₁ := fun j => G j∩smallClass W K j
  let H₂ := fun j => G j∩largeClass W K j
  change _ ≤ postHitReal J H₁ G S w+postHitReal J H₂ G S w
  unfold postHitReal
  rw [show (∑ j ∈ Finset.range J, ∑ l ∈ Finset.range J, if j≤l then (firstSlice H₁ j∩G l).indicator (S l) w else 0) = (∑ l ∈ Finset.range J, ∑ j ∈ Finset.range J, if j≤l then (firstSlice H₁ j∩G l).indicator (S l) w else 0) by exact Finset.sum_comm,
    show (∑ j ∈ Finset.range J, ∑ l ∈ Finset.range J, if j≤l then (firstSlice H₂ j∩G l).indicator (S l) w else 0) = (∑ l ∈ Finset.range J, ∑ j ∈ Finset.range J, if j≤l then (firstSlice H₂ j∩G l).indicator (S l) w else 0) by exact Finset.sum_comm,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro l hl
  have hn (H : ℕ → Set Ω) (j : ℕ) : 0 ≤ if j≤l then (firstSlice H j∩G l).indicator (S l) w else 0 := by
    split
    · exact indicator_nonneg (fun _ _ => hS l _) _
    · exact le_rfl
  have hsum (H : ℕ → Set Ω) : 0 ≤ ∑ j ∈ Finset.range J, if j≤l then (firstSlice H j∩G l).indicator (S l) w else 0 :=
    Finset.sum_nonneg fun j _ => hn H j
  by_cases hg : w∈G l
  · rw [indicator_of_mem hg]
    by_cases he : W l w≤K
    · have h : w∈H₁ l := ⟨hg,he⟩
      obtain ⟨j,hjl,hj⟩ := firstSlice_exists ⟨l,le_rfl,h⟩
      have hj' : j∈Finset.range J := Finset.mem_range.mpr (hjl.trans_lt (Finset.mem_range.mp hl))
      have haux : S l w ≤ ∑ i ∈ Finset.range J, if i≤l then (firstSlice H₁ i∩G l).indicator (S l) w else 0 := by
        simpa only [if_pos hjl,indicator_of_mem (show w∈firstSlice H₁ j∩G l from ⟨hj,hg⟩)] using
          (Finset.single_le_sum (f:=fun i => if i≤l then (firstSlice H₁ i∩G l).indicator (S l) w else 0)
            (fun i _ => hn H₁ i) hj')
      exact haux.trans (le_add_of_nonneg_right (hsum H₂))
    · have h : w∈H₂ l := ⟨hg,lt_of_not_ge he⟩
      obtain ⟨j,hjl,hj⟩ := firstSlice_exists ⟨l,le_rfl,h⟩
      have hj' : j∈Finset.range J := Finset.mem_range.mpr (hjl.trans_lt (Finset.mem_range.mp hl))
      have haux : S l w ≤ ∑ i ∈ Finset.range J, if i≤l then (firstSlice H₂ i∩G l).indicator (S l) w else 0 := by
        simpa only [if_pos hjl,indicator_of_mem (show w∈firstSlice H₂ j∩G l from ⟨hj,hg⟩)] using
          (Finset.single_le_sum (f:=fun i => if i≤l then (firstSlice H₂ i∩G l).indicator (S l) w else 0)
            (fun i _ => hn H₂ i) hj')
      exact haux.trans (le_add_of_nonneg_left (hsum H₁))
  · rw [indicator_of_notMem hg]
    exact add_nonneg (hsum H₁) (hsum H₂)

theorem small_first_weight {Ω : Type*} (J : ℕ) (E : Set Ω) (G : ℕ → Set Ω)
    (W : ℕ → Ω → ℝ) {K : ℝ} (hK : 0≤K) (hG : ∀ j<J, G j⊆E) (w : Ω) :
    firstWeightReal J (fun j => G j∩smallClass W K j) W w ≤ E.indicator (fun _ => K) w := by
  let H := fun j => G j∩smallClass W K j
  by_cases hi : ∃ j<J, w∈H j
  · obtain ⟨j,hj,hw⟩ := hi
    obtain ⟨k,hkj,hk⟩ := firstSlice_exists ⟨j,le_rfl,hw⟩
    rw [firstWeightReal_hit (hkj.trans_lt hj) hk,indicator_of_mem (hG k (hkj.trans_lt hj) hk.1.1)]
    exact hk.1.2
  · rw [firstWeightReal_miss (H:=H) (by simpa using hi)]
    exact indicator_nonneg (fun _ _ => hK) _

theorem small_first_weight_mean {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsFiniteMeasure Q]
    (J : ℕ) (E : Set Ω) (G : ℕ → Set Ω)
    (W : ℕ → Ω → ℝ) {K : ℝ} (hK : 0≤K) (hG : ∀ j<J, G j⊆E)
    (hE : MeasurableSet E) (hH : ∀ j, MeasurableSet (firstSlice (fun i => G i∩smallClass W K i) j))
    (hW : ∀ j, Integrable (W j) Q) :
    (∫ w, firstWeightReal J (fun j => G j∩smallClass W K j) W w ∂Q) ≤ K*Q.real E := by
  have iW : Integrable (firstWeightReal J (fun j => G j∩smallClass W K j) W) Q :=
    integrable_finsetSum _ fun j _ => (hW j).indicator (hH j)
  have hi := integral_mono iW ((integrable_const K).indicator hE) (small_first_weight J E G W hK hG)
  rw [integral_indicator hE,setIntegral_const,smul_eq_mul,mul_comm] at hi
  exact hi

end Unified.DotTakeover.SampleUpper
#print axioms Unified.DotTakeover.SampleUpper.two_class_cover
#print axioms Unified.DotTakeover.SampleUpper.small_first_weight_mean

