import Unified.Theory10.StateOrder
import Mathlib.MeasureTheory.SetAlgebra
import Mathlib.MeasureTheory.OuterMeasure.OfAddContent

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory10
open TopologicalSpace Unified.Gaussian

def ringSets := generateSetAlgebra (countableBasis ℝ)

theorem ring_count : ringSets.Countable :=
  countable_generateSetAlgebra (countable_countableBasis ℝ)

theorem ring_alg : IsSetAlgebra ringSets := isSetAlgebra_generateSetAlgebra

theorem ring_gen : (inferInstance : MeasurableSpace ℝ) = MeasurableSpace.generateFrom ringSets := by
  rw [ringSets,generateFrom_generateSetAlgebra_eq]
  exact (isBasis_countableBasis ℝ).borel_eq_generateFrom

theorem ring_meas {s : Set ℝ} (hs : s ∈ ringSets) : MeasurableSet s :=
  ring_gen.ge s (MeasurableSpace.measurableSet_generateFrom hs)

theorem union_mem_ring (d : BasisFamily) : openUnion d ∈ ringSets :=
  ring_alg.biUnion_mem (s := fun i : ↥(countableBasis ℝ) => (i : Set ℝ)) d
    fun i _ => self_subset_generateSetAlgebra i.property

def DominatedContent (ν : FiniteMeasure ℝ) (r : Set ℝ → ℝ) : Prop :=
  r ∅ = 0 ∧
  (∀ s ∈ ringSets, 0 ≤ r s ∧ ENNReal.ofReal (r s) ≤ ν.toMeasure s) ∧
  ∀ s ∈ ringSets, ∀ t ∈ ringSets, Disjoint s t → r (s ∪ t) = r s + r t

/-- Domination transfers continuity at the empty set to the content. -/
theorem content_sigma (ν : FiniteMeasure ℝ) (m : AddContent ℝ≥0∞ ringSets)
    (h : ∀ s ∈ ringSets, m s ≤ ν.toMeasure s) :
    m.IsSigmaSubadditive := by
  apply isSigmaSubadditive_of_addContent_iUnion_eq_tsum ring_alg.isSetRing
  intro f hf hu hd
  refine addContent_iUnion_eq_sum_of_tendsto_zero ring_alg.isSetRing m
    (fun s hs => ne_of_lt ((h s hs).trans_lt (measure_lt_top _ _))) ?_ hf hu hd
  intro s hs ha he
  have ht := tendsto_measure_iInter_atTop (μ := ν.toMeasure)
    (fun i => (ring_meas (hs i)).nullMeasurableSet) ha ⟨0,measure_ne_top _ _⟩
  rw [he,measure_empty] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun i => bot_le) (fun i => h _ (hs i))

theorem extend_content {ν : FiniteMeasure ℝ} {r : Set ℝ → ℝ} (h : DominatedContent ν r) :
    ∃ μ : FiniteMeasure ℝ, μ.toMeasure ≤ ν.toMeasure ∧
      ∀ s ∈ ringSets, μ.toMeasure s = ENNReal.ofReal (r s) := by
  let m := ring_alg.isSetRing.addContent_of_union (fun s => ENNReal.ofReal (r s))
    (by simp [h.1]) (fun {s t} hs ht hd => by
      rw [h.2.2 s hs t ht hd,ENNReal.ofReal_add (h.2.1 s hs).1 (h.2.1 t ht).1])
  have hσ := content_sigma ν m (fun s hs => (h.2.1 s hs).2)
  let μ := m.measure ring_alg.isSetRing.isSetSemiring ring_gen.le hσ
  have hm (s : Set ℝ) (hs : s ∈ ringSets) : μ s = ENNReal.ofReal (r s) :=
    m.measure_eq ring_alg.isSetRing.isSetSemiring ring_gen hσ hs
  have hi : IsFiniteMeasure μ := ⟨by rw [hm _ ring_alg.univ_mem]; exact ENNReal.ofReal_lt_top⟩
  refine ⟨⟨μ,hi⟩,?_,hm⟩
  apply measure_order
  intro d
  exact (hm _ (union_mem_ring d)).le.trans (h.2.1 _ (union_mem_ring d)).2

end Unified.Theory10
