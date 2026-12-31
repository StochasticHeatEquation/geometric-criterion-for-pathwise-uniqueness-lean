import Unified.Theory01.WhiteSuccessHeat

open MeasureTheory Set Filter Topology SheTheorem Unified Unified.Gaussian
open Unified.Local16.Control Theory05.Walsh
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace Unified.Theory01.WhiteSuccess

variable {D γ K C M q η δ N : ℝ} {n : ℕ} {S : Set ℝ}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ} {T : ℝ≥0}

variable {Q : Measure Ω} [IsProbabilityMeasure Q]

theorem mass_quarter (A : ℝ → ℝ) (hm : 0 ≤ M)
    (hi : Integrable (fun ω => pair (X T ω) (heatKernel (D/2))) Q)
    (he : (∫ ω, pair (X T ω) (heatKernel (D/2)) ∂Q) ≤ Real.exp (supA A) * (2*M)) :
    Q.real {ω | massThreshold A M < pair (X T ω) (heatKernel (D/2))} ≤ 1/4 := by
  let Y := fun ω => pair (X T ω) (heatKernel (D/2))
  let B := massThreshold A M
  have hp : 0 < B := by unfold B massThreshold; positivity
  have hn : 0 ≤ᵐ[Q] Y := ae_of_all _ fun ω => integral_nonneg (heatKernel_nonneg _)
  have hh := mul_meas_ge_le_integral_of_nonneg hn hi B
  apply le_trans (measureReal_mono (μ := Q)
    (show {ω | B < Y ω} ⊆ {ω | B ≤ Y ω} from fun ω h => (show B < Y ω from h).le))
  apply le_of_mul_le_mul_left _ hp
  refine hh.trans (he.trans ?_)
  unfold B massThreshold
  nlinarith [Real.exp_pos (supA A)]

/-- Absolute errors, so the bound below uses exactly a first absolute
moment under the tilted law. -/
def err (A : ℝ → ℝ) (μ : FiniteMeasure ℝ) (X : Paths.Process Ω) (T : ℝ≥0)
    (g : ℝ → ℝ) (ω : Ω) : ℝ :=
  |pair (X T ω) g - pair μ (fun x => Real.exp (A x) * g x)|

theorem tests_quarter (A : ℝ → ℝ) (f : Fin n → ℝ → ℝ) (hη : 0 < η)
    (hi : ∀ i, Integrable (err A μ X T (f i)) Q ∧
      (∫ ω, err A μ X T (f i) ω ∂Q) ≤ C * (δ + δ^((1-γ)/2) + N^(1-q) * δ^(-q/2)))
    (hb : testBudget n C ((1-γ)/2) q δ N ≤ η/4) :
    Q.real {ω | ∃ i, η ≤ err A μ X T (f i) ω} ≤ 1/4 := by
  let Y := fun ω => ∑ i, err A μ X T (f i) ω
  have hY : Integrable Y Q := integrable_finsetSum _ (fun i _ => (hi i).1)
  have pos (ω : Ω) (i : Fin n) : 0 ≤ err A μ X T (f i) ω := abs_nonneg _
  have hn : 0 ≤ᵐ[Q] Y := ae_of_all _ fun ω => Finset.sum_nonneg (fun i _ => pos ω i)
  have hs : {ω | ∃ i, η ≤ err A μ X T (f i) ω} ⊆ {ω | η ≤ Y ω} := by
    rintro ω ⟨i,hω⟩
    exact hω.trans (Finset.single_le_sum (f := fun j => err A μ X T (f j) ω)
      (fun j _ => pos ω j) (Finset.mem_univ i))
  have he : (∫ ω, Y ω ∂Q) ≤ testBudget n C ((1-γ)/2) q δ N := by
    unfold Y
    rw [integral_finsetSum _ (fun i _ => (hi i).1)]
    apply le_trans (Finset.sum_le_sum fun i _ => (hi i).2)
    simp [testBudget]
  refine (measureReal_mono hs).trans (le_of_mul_le_mul_left ?_ hη)
  exact (mul_meas_ge_le_integral_of_nonneg hn hY η).trans (he.trans (hb.trans_eq (by ring)))

theorem joint_half (A : ℝ → ℝ) (f : Fin n → ℝ → ℝ)
    (ht : Q.real {ω | ∃ i, η ≤ err A μ X T (f i) ω} ≤ 1/4)
    (hm : Q.real {ω | massThreshold A M < pair (X T ω) (heatKernel (D/2))} ≤ 1/4) :
    1/2 ≤ Q.real (success A μ X f D M η T) := by
  let E := success A μ X f D M η T
  let B := {ω | ∃ i, η ≤ err A μ X T (f i) ω}
  let H := {ω | massThreshold A M < pair (X T ω) (heatKernel (D/2))}
  have cover : univ ⊆ E ∪ (B ∪ H) := by
    intro ω _
    by_cases he : ∀ i, err A μ X T (f i) ω < η
    · rcases le_or_gt (pair (X T ω) (heatKernel (D/2))) (massThreshold A M) with h|h
      · exact Or.inl ⟨he,h⟩
      · exact Or.inr (Or.inr h)
    · push Not at he
      exact Or.inr (Or.inl he)
  have h := (measureReal_mono (μ := Q) cover).trans (measureReal_union_le (μ := Q) E (B ∪ H))
  rw [probReal_univ] at h
  have u := (measureReal_union_le (μ := Q) B H).trans (add_le_add ht hm)
  change 1/2 ≤ Q.real E
  linarith

end Unified.Theory01.WhiteSuccess
