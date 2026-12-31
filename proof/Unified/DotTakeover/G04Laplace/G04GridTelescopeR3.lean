import Unified.DotTakeover.G04Laplace.G04SmoothJointR1
open MeasureTheory Set Filter Unified SheTheorem
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
namespace G04.Dual.Grid

/-- Exact finite telescoping payment, with an endpoint reading in the one
crossing cell, rather than dropping or double-charging that cell. -/
theorem finite_telescope (H C Fpay Dpay : ℕ → ℝ≥0∞) (n : ℕ)
    (he : ∀ i < n, H i + Dpay i = H (i+1) + C i + Fpay i) :
    H 0 + (∑ i ∈ Finset.range n, Dpay i) =
      H n + (∑ i ∈ Finset.range n, C i) + (∑ i ∈ Finset.range n, Fpay i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hi := ih (fun i hi => he i (Nat.lt_succ_of_lt hi))
    simp only [Finset.sum_range_succ]
    rw [← add_assoc,hi]
    calc
      _ = (H n + Dpay n) + (∑ i ∈ Finset.range n, C i) +
          (∑ i ∈ Finset.range n, Fpay i) := by ac_rfl
      _ = _ := by rw [he n (Nat.lt_succ_self _)]; ac_rfl

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {A : ℕ → Set Ω}

/-- Decreasing survival events partition the exits. Each crossing point
belongs to exactly one sector, even when its physical mark is large. -/
theorem crossing_measure_sum (hm : ∀ i, MeasurableSet (A i))
    (hA : Antitone A) (n : ℕ) :
    Q (A n) + (∑ i ∈ Finset.range n, Q (A i \ A (i+1))) = Q (A 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he := measure_sdiff_add_inter (μ:=Q) (A n) (hm (n+1))
    rw [inter_eq_right.mpr (hA (Nat.le_succ n)),add_comm] at he
    rw [Finset.sum_range_succ]
    calc
      _ = (Q (A (n+1)) + Q (A n \ A (n+1))) + ∑ i ∈ Finset.range n, Q (A i \ A (i+1)) := by ac_rfl
      _ = Q (A 0) := by rw [he,ih]

theorem crossing_budget (hm : ∀ i, MeasurableSet (A i))
    (hA : Antitone A) (n : ℕ) (C : ℕ → ℝ≥0∞)
    (hC : ∀ i < n, C i ≤ Q (A i \ A (i+1))) :
    Q (A 0)ᶜ + (∑ i ∈ Finset.range n, C i) ≤ Q (A n)ᶜ := by
  have hsum := crossing_measure_sum (Q:=Q) hm hA n
  have hsum' : Q (A n) + (Q (A 0)ᶜ + ∑ i ∈ Finset.range n, C i) ≤ 1 := by
    calc
      _ ≤ Q (A n) + (Q (A 0)ᶜ + ∑ i ∈ Finset.range n, Q (A i \ A (i+1))) := by
        have hh := Finset.sum_le_sum (fun i hi => hC i (Finset.mem_range.mp hi))
        exact add_le_add_right (add_le_add_right hh _) _
      _ = Q (A 0) + Q (A 0)ᶜ := by rw [← hsum]; ac_rfl
      _ = 1 := by rw [measure_add_measure_compl (hm 0),measure_univ]
  have hfin : Q (A n) ≠ ∞ := measure_ne_top _ _
  apply (ENNReal.add_le_add_iff_left hfin).mp
  rw [measure_add_measure_compl (hm n),measure_univ]
  exact hsum'

theorem setLIntegral_split (A B : Set Ω) (hB : MeasurableSet B) (hAB : B ⊆ A)
    (g : Ω → ℝ≥0∞) :
    (∫⁻ ω in A, g ω ∂Q) =
      (∫⁻ ω in B, g ω ∂Q) + ∫⁻ ω in A \ B, g ω ∂Q := by
  have hs : A = (A \ B) ∪ B := by
    ext ω
    constructor
    · intro h
      by_cases hb : ω ∈ B
      · exact Or.inr hb
      · exact Or.inl ⟨h,hb⟩
    · rintro (h|h)
      · exact h.1
      · exact hAB h
  nth_rw 1 [hs]
  rw [lintegral_union hB disjoint_sdiff_left,add_comm]

end G04.Dual.Grid
#print axioms G04.Dual.Grid.finite_telescope
#print axioms G04.Dual.Grid.crossing_measure_sum
#print axioms G04.Dual.Grid.crossing_budget
#print axioms G04.Dual.Grid.setLIntegral_split
