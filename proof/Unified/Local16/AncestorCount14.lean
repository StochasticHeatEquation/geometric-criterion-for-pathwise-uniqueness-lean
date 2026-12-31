import Unified.Local16.AncestorLabels14

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped BigOperators NNReal ENNReal
namespace Unified.Local16.Ancestor14
open Classical
local instance : DecidablePred (fun (_ : ℕ) => True) := fun _ => inferInstance

def grid (N : ℕ) : Finset ℕ := Finset.Icc 3 N
def late (N : ℕ) : Finset ℕ := Finset.Icc (N/2) N

def badCount (N : ℕ) (p : ℕ → Prop) [DecidablePred p] : ℕ :=
  ((grid N).filter p).card

def goodLate (N : ℕ) (p q : ℕ → Prop) [DecidablePred p] [DecidablePred q] : Finset ℕ :=
  (late N).filter fun i => ¬p i ∧ ¬q i

/-- Original counting threshold: two bad sets of at most N/8 each
leave at least N/5 late grid positions when N≥6. -/
theorem goodLate_card (N : ℕ) (hN : 6 ≤ N) (p q : ℕ → Prop)
    [DecidablePred p] [DecidablePred q]
    (hp : (badCount N p : ℝ) ≤ (N:ℝ)/8)
    (hq : (badCount N q : ℝ) ≤ (N:ℝ)/8) :
    (N:ℝ)/5 ≤ ((goodLate N p q).card : ℝ) := by
  classical
  have hsub : late N ⊆ goodLate N p q ∪ ((grid N).filter p) ∪ ((grid N).filter q) := by
    intro i hi
    have hlate := Finset.mem_Icc.mp hi
    have hg : i ∈ grid N := Finset.mem_Icc.mpr ⟨by omega,hlate.2⟩
    by_cases hp : p i
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hg,hp⟩))
    by_cases hq : q i
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hg,hq⟩)
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi,hp,hq⟩))
  have hcard : (late N).card ≤ (goodLate N p q).card + badCount N p + badCount N q := by
    calc
      _ ≤ (goodLate N p q ∪ ((grid N).filter p) ∪ ((grid N).filter q)).card :=
        Finset.card_le_card hsub
      _ ≤ (goodLate N p q ∪ ((grid N).filter p)).card + ((grid N).filter q).card :=
        Finset.card_union_le _ _
      _ ≤ _ := Nat.add_le_add_right (Finset.card_union_le _ _) _
  have hsize : N ≤ 2 * (late N).card := by
    simp only [late, Nat.card_Icc]
    omega
  have hcardR : ((late N).card : ℝ) ≤
      ((goodLate N p q).card : ℝ) + (badCount N p : ℝ) + (badCount N q : ℝ) := by
    exact_mod_cast hcard
  have hsizeR : (N:ℝ) ≤ 2 * ((late N).card : ℝ) := by exact_mod_cast hsize
  linarith

/-- With the exact two bad-event cutoffs, convert the surviving total
label weight into the sum of the weights at inside/low late hits. -/
theorem goodLate_weight (N : ℕ) (hN : 6 ≤ N) (p q : ℕ → Prop)
    [DecidablePred p] [DecidablePred q] (w : ℝ) (hw : 0 ≤ w)
    (hp : (badCount N p : ℝ) ≤ (N:ℝ)/8)
    (hq : (badCount N q : ℝ) ≤ (N:ℝ)/8) :
    (N:ℝ)/5 * w ≤ ∑ i ∈ late N, if ¬p i ∧ ¬q i then w else 0 := by
  have h := mul_le_mul_of_nonneg_right (goodLate_card N hN p q hp hq) hw
  rw [← Finset.sum_filter] 
  simpa [goodLate] using h

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Integrated original weight-count step, valid on the actual outcome/label
space. Events p,q are the exterior and high-density failures. -/
theorem goodLate_integral (N : ℕ) (hN : 6 ≤ N)
    (p q : ℕ → Set Ω) (hp : ∀ i, MeasurableSet (p i)) (hq : ∀ i, MeasurableSet (q i))
    (G : Set Ω) (hG : MeasurableSet G) (w : Ω → ℝ) (hw : Integrable w P)
    (hw0 : ∀ᵐ ω ∂P, 0 ≤ w ω)
    (hgood : ∀ ω ∈ G,
      (badCount N (fun i => ω ∈ p i) : ℝ) ≤ (N:ℝ)/8 ∧
      (badCount N (fun i => ω ∈ q i) : ℝ) ≤ (N:ℝ)/8) :
    (N:ℝ)/5 * (∫ ω in G, w ω ∂P) ≤
      ∑ i ∈ late N, ∫ ω in (p i ∪ q i)ᶜ, w ω ∂P := by
  classical
  rw [← integral_indicator hG,← integral_const_mul]
  simp_rw [← integral_indicator ((hp _).union (hq _)).compl]
  rw [← integral_finsetSum]
  · apply integral_mono_ae ((hw.indicator hG).const_mul _)
      (integrable_finsetSum _ fun i _ => hw.indicator ((hp i).union (hq i)).compl)
    filter_upwards [hw0] with ω hwω
    by_cases hg : ω ∈ G
    · rw [indicator_of_mem hg]
      have h := goodLate_weight N hN (fun i => ω ∈ p i) (fun i => ω ∈ q i)
        (w ω) hwω (hgood ω hg).1 (hgood ω hg).2
      refine h.trans_eq ?_
      apply Finset.sum_congr rfl
      intro i hi
      simp only [Set.indicator,mem_compl_iff,mem_union,not_or]
    · rw [indicator_of_notMem hg,mul_zero]
      apply Finset.sum_nonneg
      intro i hi
      by_cases h : ω ∈ (p i ∪ q i)ᶜ
      · rw [indicator_of_mem h]; exact hwω
      · rw [indicator_of_notMem h]
  · exact fun i _ => hw.indicator ((hp i).union (hq i)).compl

#print axioms goodLate_card
#print axioms goodLate_weight
#print axioms goodLate_integral
end Unified.Local16.Ancestor14
