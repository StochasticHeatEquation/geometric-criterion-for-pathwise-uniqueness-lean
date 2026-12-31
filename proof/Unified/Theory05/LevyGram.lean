import Unified.Theory05.LevyProjection
import SheTheorem.WhiteNoise

noncomputable section
namespace Theory05.Levy
open MeasureTheory ProbabilityTheory Set SheTheorem
open scoped NNReal ENNReal
variable {d : ℕ}

def gram (B : Fin d → NoiseSet) (c : Fin d → ℝ) :=
  ∑ i, ∑ j, c i * c j * volume.real ((B i).carrier ∩ (B j).carrier)

/-- Positive semidefiniteness from the original product Lebesgue measure. -/
theorem gram_nonneg (B : Fin d → NoiseSet) (c : Fin d → ℝ) : 0 ≤ gram B c := by
  let f (i j : Fin d) (p : ℝ × ℝ) :=
    c i * c j * ((B i).carrier ∩ (B j).carrier).indicator (1 : ℝ × ℝ → ℝ) p
  have hi (i j : Fin d) : Integrable (f i j) volume :=
    (((integrable_indicator_iff ((B i).measurable.inter (B j).measurable)).mpr
      (integrableOn_const (C := (1:ℝ))
        (measure_ne_top_of_subset inter_subset_left (B i).finiteVolume))).const_mul _)
  have he : (∫ p, ∑ i, ∑ j, f i j p) = gram B c := by
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ (fun j _ => hi i j)]
    exact Finset.sum_congr rfl fun j _ => by
      unfold f
      rw [integral_const_mul, integral_indicator_one ((B i).measurable.inter (B j).measurable)]
  rw [← he]
  apply integral_nonneg
  intro p
  have hh : (∑ i, ∑ j, f i j p) =
      (∑ i, c i * (B i).carrier.indicator (1 : ℝ × ℝ → ℝ) p)^2 := by
    rw [sq,Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h : p ∈ (B i).carrier <;> by_cases g : p ∈ (B j).carrier <;>
      simp [f,indicator,h,g]
  exact le_trans (sq_nonneg _) hh.ge

def untilSet (B : NoiseSet) (t : ℝ≥0) : Set (ℝ × ℝ) := B.carrier ∩ {p | p.1 ≤ (t:ℝ)}

def window (B : NoiseSet) (s t : ℝ≥0) : NoiseSet where
  carrier := B.carrier ∩ {p | (s:ℝ) < p.1 ∧ p.1 ≤ (t:ℝ)}
  measurable := B.measurable.inter ((measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_le measurable_fst measurable_const))
  nonnegTime := fun p h => B.nonnegTime p h.1
  finiteVolume := measure_ne_top_of_subset inter_subset_left B.finiteVolume

def clock (B : Fin d → NoiseSet) (i j : Fin d) (t : ℝ≥0) :=
  volume.real (untilSet (B i) t ∩ untilSet (B j) t)

theorem clock_diff (B : Fin d → NoiseSet) (i j : Fin d) {s t : ℝ≥0} (hst : s ≤ t) :
    clock B i j t - clock B i j s =
      volume.real ((window (B i) s t).carrier ∩ (window (B j) s t).carrier) := by
  have hs (A : NoiseSet) : untilSet A s ⊆ untilSet A t :=
    fun _ h => ⟨h.1,le_trans h.2 (NNReal.coe_le_coe.mpr hst)⟩
  have hm (A : NoiseSet) : MeasurableSet (untilSet A s) :=
    A.measurable.inter (measurableSet_le measurable_fst measurable_const)
  unfold clock
  rw [← measureReal_sdiff (inter_subset_inter (hs (B i)) (hs (B j)))
    ((hm (B i)).inter (hm (B j))) (measure_ne_top_of_subset
      (fun _ h => h.1.1) (B i).finiteVolume)]
  congr 1
  ext p
  simp only [untilSet,window,mem_sdiff,mem_inter_iff,mem_ofPred_eq, ← not_le]
  tauto

theorem window_variance (B : Fin d → NoiseSet) (c : Fin d → ℝ)
    {s t : ℝ≥0} (hst : s ≤ t) :
    variance (clock B) c s t = gram (fun i => window (B i) s t) c := by
  simp only [variance,gram,clock_diff B _ _ hst]

theorem clock_mono (B : Fin d → NoiseSet) (c : Fin d → ℝ) : Monotone (quad (clock B) c) := by
  intro s t hst
  rw [← sub_nonneg,quad_diff,window_variance B c hst]
  exact gram_nonneg _ _

#print axioms clock_mono
end Theory05.Levy
