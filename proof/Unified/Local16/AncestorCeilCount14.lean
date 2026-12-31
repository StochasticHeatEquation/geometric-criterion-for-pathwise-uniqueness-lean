import Unified.Local16.AncestorCount14

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped BigOperators NNReal ENNReal
namespace Unified.Local16.Ancestor14
open Classical
def lateExact (N : ℕ) : Finset ℕ := Finset.Icc ((N+1)/2) N
def goodLateExact (N : ℕ) (p q : ℕ → Prop) [DecidablePred p] [DecidablePred q] : Finset ℕ :=
  (lateExact N).filter fun i => ¬p i ∧ ¬q i
theorem goodLateExact_card (N : ℕ) (hN : 6 ≤ N) (p q : ℕ → Prop)
    [DecidablePred p] [DecidablePred q]
    (hp : (badCount N p : ℝ) ≤ (N:ℝ)/8)
    (hq : (badCount N q : ℝ) ≤ (N:ℝ)/8) :
    (N:ℝ)/5 ≤ ((goodLateExact N p q).card : ℝ) := by
  classical
  have hsub : lateExact N ⊆ goodLateExact N p q ∪ ((grid N).filter p) ∪ ((grid N).filter q) := by
    intro i hi
    have hlate := Finset.mem_Icc.mp hi
    have hg : i ∈ grid N := Finset.mem_Icc.mpr ⟨by omega,hlate.2⟩
    by_cases hp : p i
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hg,hp⟩))
    by_cases hq : q i
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hg,hq⟩)
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi,hp,hq⟩))
  have hcard : (lateExact N).card ≤ (goodLateExact N p q).card + badCount N p + badCount N q := by
    calc
      _ ≤ (goodLateExact N p q ∪ ((grid N).filter p) ∪ ((grid N).filter q)).card :=
        Finset.card_le_card hsub
      _ ≤ (goodLateExact N p q ∪ ((grid N).filter p)).card + ((grid N).filter q).card :=
        Finset.card_union_le _ _
      _ ≤ _ := Nat.add_le_add_right (Finset.card_union_le _ _) _
  have hsize : N ≤ 2 * (lateExact N).card := by
    simp only [lateExact, Nat.card_Icc]
    omega
  have hcardR : ((lateExact N).card : ℝ) ≤
      ((goodLateExact N p q).card : ℝ) + (badCount N p : ℝ) + (badCount N q : ℝ) := by
    exact_mod_cast hcard
  have hsizeR : (N:ℝ) ≤ 2 * ((lateExact N).card : ℝ) := by exact_mod_cast hsize
  linarith

/-- With the exact two bad-event cutoffs, convert the surviving total
label weight into the sum of the weights at inside/low lateExact hits. -/
theorem goodLateExact_weight (N : ℕ) (hN : 6 ≤ N) (p q : ℕ → Prop)
    [DecidablePred p] [DecidablePred q] (w : ℝ) (hw : 0 ≤ w)
    (hp : (badCount N p : ℝ) ≤ (N:ℝ)/8)
    (hq : (badCount N q : ℝ) ≤ (N:ℝ)/8) :
    (N:ℝ)/5 * w ≤ ∑ i ∈ lateExact N, if ¬p i ∧ ¬q i then w else 0 := by
  have h := mul_le_mul_of_nonneg_right (goodLateExact_card N hN p q hp hq) hw
  rw [← Finset.sum_filter] 
  simpa [goodLateExact] using h

#print axioms goodLateExact_card
#print axioms goodLateExact_weight
end Unified.Local16.Ancestor14
