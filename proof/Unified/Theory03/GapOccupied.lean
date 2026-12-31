import Unified.Theory03.AtomicReadings
import Mathlib.Probability.Kernel.Defs
import Mathlib.Topology.Algebra.Group.Pointwise

open MeasureTheory ProbabilityTheory Set SheTheorem
open scoped Pointwise
noncomputable section
namespace Unified.Theory03.Forward
local notation "FM" => FiniteMeasure ℝ

variable {b k D R l u : ℝ} {ξ : FM} {Q : Kernel FM FM}

/-- Applies both to the open window and the closed pieces of its cover. -/
theorem measurable_occupied {A : Set ℝ} (ha : MeasurableSet A) :
    MeasurableSet {ν : FM | 0 < ν.toMeasure A} :=
  measurableSet_lt measurable_const ((Measure.measurable_coe ha).comp measurable_subtypeVal)

theorem measurable_occupied_probability (Q : Kernel FM FM) (l u : ℝ) :
    Measurable (fun ξ => (Q ξ).real {ν : FM | 0 < ν.toMeasure (Ioo l u)}) :=
  (Q.measurable_coe (measurable_occupied measurableSet_Ioo)).ennreal_toReal

/-- The action of the heat semigroup on the indicator, integrated against
the physical start. Kernel symmetry reconciles the two argument orders. -/
theorem gapPair_indicator (ξ : FM) (b : ℝ) {A : Set ℝ} (ha : MeasurableSet A) :
    (∫ z, (∫ y, heatKernel b (y-z) * A.indicator (fun _ => (1:ℝ)) y) ∂ξ.toMeasure) =
      gapPair ξ b A := by
  unfold gapPair
  apply integral_congr_ae
  filter_upwards with z
  rw [← integral_indicator ha]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ A
  · rw [indicator_of_mem hy, indicator_of_mem hy, mul_one, ← neg_sub z y, heatKernel_neg]
  rw [indicator_of_notMem hy, indicator_of_notMem hy, mul_zero]

/-- The sole survival hypothesis concerns one closed interval of length
at most √b. The scalar exponent is written as in difference-survival. -/
def ShortGapSurvival (Q : Kernel FM FM) (ξ : FM) (b k D R : ℝ) : Prop :=
  ∀ s t : ℝ, s < t → t-s ≤ Real.sqrt b →
    (Q ξ).real {ν : FM | 0 < ν.toMeasure (Icc s t)} ≤
      D * b^(-(k+1/2)) * (∫ z, (∫ y, heatKernel b (y-z) *
        (Icc s t + Ioo (-(4*R*Real.sqrt b)) (4*R*Real.sqrt b)).indicator
          (fun _ => (1:ℝ)) y) ∂ξ.toMeasure)

theorem gap_cell_budget (h : ShortGapSurvival Q ξ b k D R)
    (hb : 0 < b) (hlu : l < u) (j : Fin (gapCount l u b)) :
    (Q ξ).real {ν : FM | 0 < ν.toMeasure (gapCell l u b j)} ≤
      D * b^(-k-1/2) * gapPair ξ b (gapWindow l u R b j) := by
  obtain ⟨s,t,he,hs,ht⟩ := ((gap_cover hb hlu).2 j).2
  have hh := h s t hs ht
  rw [gapPair_indicator ξ b isOpen_Ioo.add_left.measurableSet,
    show -(k+1/2) = -k-1/2 by ring] at hh
  rw [gapWindow,he]
  exact hh

/-- Positive mass on the open interval implies positive mass on some
closed cell. Possible endpoint atoms only enlarge the union event. -/
theorem gap_occupied_budget [IsMarkovKernel Q] (hb : 0 < b) (hlu : l < u)
    (h : ShortGapSurvival Q ξ b k D R) :
    (Q ξ).real {ν : FM | 0 < ν.toMeasure (Ioo l u)} ≤
      ∑ j, D * b^(-k-1/2) * gapPair ξ b (gapWindow l u R b j) := by
  let E (j : Fin (gapCount l u b)) := {ν : FM | 0 < ν.toMeasure (gapCell l u b j)}
  have sub : {ν : FM | 0 < ν.toMeasure (Ioo l u)} ⊆ ⋃ j, E j := by
    intro ν hν
    have hm : 0 < ν.toMeasure (⋃ j, gapCell l u b j) :=
      lt_of_lt_of_le hν (measure_mono (gap_cover hb hlu).1)
    exact mem_iUnion.mpr (exists_measure_pos_of_not_measure_iUnion_null hm.ne')
  exact (measureReal_mono sub).trans ((measureReal_iUnion_fintype_le E).trans
    (Finset.sum_le_sum fun j _ => gap_cell_budget h hb hlu j))

/-- The same constants apply to every window of a finite configuration.
The start need not be atomic. With m=0 the conclusion is vacuous. -/
theorem gap_occupied_fin [IsMarkovKernel Q] {m : ℕ} (x l u : Fin m → ℝ)
    (hb : 0 < b) (hlu : ∀ i, l i < u i) (h : ShortGapSurvival Q ξ b k D R) :
    ∀ i, (Q ξ).real {ν : FM | 0 < ν.toMeasure (Ioo (l i) (u i))} ≤
      ∑ j : Fin (gapCount (l i) (u i) b),
        D * b^(-k-1/2) * atomicReads x l u b k R ξ (.inr ⟨i,j⟩) :=
  fun i => gap_occupied_budget hb (hlu i) h

#check measurable_occupied
#print axioms measurable_occupied
#check measurable_occupied_probability
#print axioms measurable_occupied_probability
#check gapPair_indicator
#print axioms gapPair_indicator
#check ShortGapSurvival
#print axioms ShortGapSurvival
#check gap_cell_budget
#print axioms gap_cell_budget
#check gap_occupied_budget
#print axioms gap_occupied_budget
#check gap_occupied_fin
#print axioms gap_occupied_fin
end Unified.Theory03.Forward
