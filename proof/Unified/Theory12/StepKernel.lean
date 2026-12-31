import Unified.Theory12.Variation

noncomputable section
open MeasureTheory Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12

open scoped Matrix
variable {n : ℕ}

def stair (X : sites n → ℝ) (x : ℝ) := zeroOutside (sites n) X (cell n x)

def seed (n : ℕ) (μ : Measure ℝ) (i : sites n) := μ.real (tile n i.val) / (1/n)

theorem stair_inside {i : sites n} {x : ℝ} (hi : cell n x = i.val) (X : sites n → ℝ) :
    stair X x = X i := by
  simp [stair, zeroOutside, hi, i.property]

theorem stair_outside {x : ℝ} (hx : cell n x ∉ sites n) (X : sites n → ℝ) :
    stair X x = 0 := by simp [stair, zeroOutside, hx]

theorem kernel_out {x y : ℝ} (t : ℝ) (h : cell n y ∉ sites n ∨ cell n x ∉ sites n) :
    density (box n) n t x y = 0 := by
  apply kernel_exterior
  rw [← sites_box]
  exact h

theorem step_single (hn : 0 < n) (v : sites n → ℝ) (y : ℝ) :
    (∑ j : sites n, (tile n j.val).indicator (fun _ => v j) y) = stair v y := by
  by_cases h : cell n y ∈ sites n
  · let j : sites n := ⟨cell n y,h⟩
    rw [Finset.sum_eq_single j, Set.indicator_of_mem ((tile_iff hn y j.val).mpr rfl)]
    · exact (stair_inside (i := j) (x := y) rfl v).symm
    · intro k _ hk
      exact Set.indicator_of_notMem (fun he => hk
        (Subtype.ext ((tile_iff hn _ _).mp he).symm)) _
    · simp
  · rw [stair_outside h]
    apply Finset.sum_eq_zero
    intro k _
    exact Set.indicator_of_notMem (fun he => h (((tile_iff hn _ _).mp he).symm ▸ k.property)) _

theorem step_row (hn : 0 < n) (i : sites n) {x : ℝ} (hi : cell n x = i.val)
    (t y : ℝ) (v : sites n → ℝ) (b : ℝ → ℝ) :
    (∑ j : sites n, semigroup n t i j *
      (tile n j.val).indicator (fun _ => b (v j) / (1/n)) y) =
      density (box n) n t x y * b (stair v y) := by
  have eq (j : sites n) :
      semigroup n t i j * (tile n j.val).indicator (fun _ => b (v j) / (1/n)) y =
      (tile n j.val).indicator (fun _ => semigroup n t i j * (b (v j) / (1/n))) y := by
    by_cases hj : y ∈ tile n j.val <;> simp [hj]
  simp_rw [eq]
  rw [step_single hn (fun j => semigroup n t i j * (b (v j) / (1/n)))]
  by_cases h : cell n y ∈ sites n
  · let j : sites n := ⟨cell n y,h⟩
    have hj : cell n y = j.val := rfl
    rw [stair_inside hj, stair_inside hj, backward, density_entry n t y x i j hi hj]
    ring
  · rw [stair_outside h, kernel_out t (.inl h), zero_mul]

theorem seed_integral (hn : 0 < n) (μ : Measure ℝ) [IsFiniteMeasure μ] (t x : ℝ) :
    stair (semigroup n t *ᵥ seed n μ) x = ∫ y, density (box n) n t x y ∂μ := by
  by_cases h : cell n x ∈ sites n
  · let i : sites n := ⟨cell n x,h⟩
    have hi : cell n x = i.val := rfl
    let V (j : sites n) (y : ℝ) :=
      semigroup n t i j * (tile n j.val).indicator (fun _ => (1:ℝ)/(1/n)) y
    have hm (j : sites n) : Integrable (V j) μ :=
      ((integrable_const _).indicator measurableSet_Ico).const_mul _
    have he (y : ℝ) : density (box n) n t x y = ∑ j, V j y := by
      simpa [V] using (step_row hn i hi t y 0 (fun _ => 1)).symm
    simp_rw [he]
    rw [stair_inside hi, integral_finsetSum _ (fun j _ => hm j), Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold V seed
    rw [integral_const_mul, integral_indicator (show MeasurableSet (tile n j.val) from
      measurableSet_Ico), setIntegral_const, smul_eq_mul]
    ring
  · rw [stair_outside h]
    simp only [kernel_out t (.inr h),integral_zero]

end Unified.Theory12
