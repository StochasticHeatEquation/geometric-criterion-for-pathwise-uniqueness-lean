import Unified.Local16.AncestorCutCost14
import Unified.Local16.AncestorCount14
import Unified.DotTakeover.Group12.Weighted

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology SheTheorem
open Unified Unified.Local16 Unified.Local16.Strong
open scoped NNReal ENNReal ProbabilityTheory
namespace Unified.Local16.Ancestor14
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
open Exterior

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

def leafRange (N : ℕ) := Finset.range (2^(N-2))

def outsideBad (N : ℕ) (j : ℕ) : Prop :=
  (N:ℝ)/8 < (Unified.AncestorWiener.outside (N-2) j : ℝ)

def outsideBadRange (N : ℕ) : Finset ℕ := by
  classical
  exact (leafRange N).filter (outsideBad N)

def highEvent (N : ℕ) (C : ℝ) (U : ℕ → Ω → ℝ) : Set Ω :=
  {z | (N:ℝ)/8 < SHEUnified.Group12.Count.count C U N z}

theorem highEvent_meas (N : ℕ) (C : ℝ) (U : ℕ → Ω → ℝ)
    (hU : ∀ i, Measurable (U i)) : MeasurableSet (highEvent N C U) := by
  have e : (fun z => (SHEUnified.Group12.Count.count C U N z:ℝ)) =
      (fun z => ∑ i ∈ grid N, if C < U i z then (1:ℝ) else 0) := by
    funext z
    simp only [SHEUnified.Group12.Count.count,grid, Finset.card_filter,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases h : C < U i z <;> simp [h]
  have hm : Measurable (fun z => (SHEUnified.Group12.Count.count C U N z:ℝ)) := by
    rw [e]
    exact Finset.measurable_sum _ fun i _ =>
      measurable_const.ite (measurableSet_lt measurable_const (hU i)) measurable_const
  exact measurableSet_lt measurable_const hm

def insideWeight (N i : ℕ) (w : ℕ → Ω → ℝ) (z : Ω) : ℝ :=
  ∑ j ∈ leafRange N, if Unified.AncestorWiener.flag j (N-i) then 0 else w j z

def totalWeight (N : ℕ) (w : ℕ → Ω → ℝ) (z : Ω) :=
  ∑ j ∈ leafRange N, w j z

def exteriorWeight (N : ℕ) (w : ℕ → Ω → ℝ) (z : Ω) :=
  ∑ j ∈ outsideBadRange N, w j z

/-- The exact finite counting argument, before any integration.
Paying the two bad contributions separately is valid even where they
overlap; all remaining weight has ≥N/5 good late cuts. -/
theorem pointwise_good_count (N : ℕ) (hn : 6 ≤ N) (C : ℝ) (U : ℕ → Ω → ℝ)
    (w : ℕ → Ω → ℝ) (z : Ω) (hw : ∀ j ∈ leafRange N, 0 ≤ w j z) :
    (N:ℝ)/5 * (totalWeight N w z - exteriorWeight N w z -
      (highEvent N C U).indicator (totalWeight N w) z) ≤
        ∑ i ∈ late N, {z | U i z ≤ C}.indicator (insideWeight N i w) z := by
  classical
  let p (j i : ℕ) : Prop := Unified.AncestorWiener.flag j (N-i) = true
  let q (i : ℕ) : Prop := C < U i z
  let a (j : ℕ) := if outsideBad N j then w j z else 0
  let b (j : ℕ) := if z ∈ highEvent N C U then w j z else 0
  have one (j : ℕ) (hj : j ∈ leafRange N) :
      (N:ℝ)/5 * (w j z-a j-b j) ≤
        ∑ i ∈ late N, if ¬p j i ∧ ¬q i then w j z else 0 := by
    have hr : 0 ≤ ∑ i ∈ late N, if ¬p j i ∧ ¬q i then w j z else 0 :=
      Finset.sum_nonneg fun i _ => by split <;> simp [hw j hj]
    by_cases ha : outsideBad N j
    · have hb0 : 0 ≤ b j := by unfold b; split <;> simp [hw j hj]
      have hleft : w j z-a j-b j ≤ 0 := by simp [a,ha,hb0]
      exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hleft).trans hr
    by_cases hb : z ∈ highEvent N C U
    · have hleft : w j z-a j-b j ≤ 0 := by simp [a,b,ha,hb]
      exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hleft).trans hr
    have hp' : (badCount N (p j) : ℝ) ≤ (N:ℝ)/8 := by
      have ep : badCount N (p j) = Unified.AncestorWiener.outside (N-2) j :=
        Unified.AncestorWiener.outside_count (by omega) j
      rw [ep]
      exact le_of_not_gt ha
    have hq' : (badCount N q : ℝ) ≤ (N:ℝ)/8 :=
      le_of_not_gt hb
    simpa [a,b,ha,hb] using goodLate_weight N hn (p j) q (w j z) (hw j hj) hp' hq'
  have h := Finset.sum_le_sum (s:=leafRange N) one
  have el : (∑ j ∈ leafRange N, (N:ℝ)/5*(w j z-a j-b j)) =
    (N:ℝ)/5 * (totalWeight N w z - exteriorWeight N w z -
      (highEvent N C U).indicator (totalWeight N w) z) := by
    rw [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_sub_distrib]
    have ea : (∑ j ∈ leafRange N, a j) = exteriorWeight N w z := by
      simp only [a,exteriorWeight,outsideBadRange,Finset.sum_filter]
    have eb : (∑ j ∈ leafRange N, b j) = (highEvent N C U).indicator (totalWeight N w) z := by
      by_cases hb : z ∈ highEvent N C U
      · simp [b,hb,indicator_of_mem hb,totalWeight]
      · simp [b,hb,indicator_of_notMem hb]
    rw [ea,eb]
    rfl
  have er : (∑ j ∈ leafRange N, ∑ i ∈ late N, if ¬p j i ∧ ¬q i then w j z else 0) =
      ∑ i ∈ late N, {z | U i z ≤ C}.indicator (insideWeight N i w) z := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hlow : U i z ≤ C
    · rw [indicator_of_mem hlow]
      apply Finset.sum_congr rfl
      intro j hj
      by_cases hflag : Unified.AncestorWiener.flag j (N-i) = true <;>
        simp [p,q,hflag,not_lt_of_ge hlow]
    · rw [indicator_of_notMem hlow]
      apply Finset.sum_eq_zero
      intro j hj
      simp [q,lt_of_not_ge hlow]
  rwa [el,er] at h

/-- Original integrated surviving-weight inequality with the full label
family and the *actual* high-count event from the accepted theorem. -/
theorem integrated_good_count (N : ℕ) (hn : 6 ≤ N) (C : ℝ) (U : ℕ → Ω → ℝ)
    (hU : ∀ i, Measurable (U i)) (w : ℕ → Ω → ℝ)
    (hi : ∀ j ∈ leafRange N, Integrable (w j) P)
    (h0 : ∀ j ∈ leafRange N, ∀ᵐ z ∂P, 0 ≤ w j z) :
    (N:ℝ)/5 * ((∫ z, totalWeight N w z ∂P) - (∫ z, exteriorWeight N w z ∂P) -
      (∫ z in highEvent N C U, totalWeight N w z ∂P)) ≤
      ∑ i ∈ late N, ∫ z in {z | U i z ≤ C}, insideWeight N i w z ∂P := by
  classical
  have hW : Integrable (totalWeight N w) P := integrable_finsetSum _ hi
  have hE : Integrable (exteriorWeight N w) P :=
    integrable_finsetSum _ fun j hj => hi j (by
      have hj' : j ∈ (leafRange N).filter (outsideBad N) := hj
      exact (Finset.mem_filter.mp hj').1)
  have hH := hW.indicator (highEvent_meas N C U hU)
  have hLow (i : ℕ) : MeasurableSet {z | U i z ≤ C} := measurableSet_le (hU i) measurable_const
  have hInside (i : ℕ) : Integrable (insideWeight N i w) P := by
    unfold insideWeight
    apply integrable_finsetSum
    intro j hj
    cases hb : Unified.AncestorWiener.flag j (N-i)
    · simpa [hb] using hi j hj
    · simp [hb]
  have hall : ∀ᵐ z ∂P, ∀ j ∈ leafRange N, 0 ≤ w j z := by
    apply ae_all_iff.mpr
    intro j
    by_cases hj : j ∈ leafRange N
    · exact (h0 j hj).mono fun _ hz _ => hz
    · exact ae_of_all _ fun _ h => False.elim (hj h)
  have hL : Integrable (fun z => (N:ℝ)/5 * (totalWeight N w z - exteriorWeight N w z -
      (highEvent N C U).indicator (totalWeight N w) z)) P := ((hW.sub hE).sub hH).const_mul _
  have hR : Integrable (fun z => ∑ i ∈ late N,
      {z | U i z ≤ C}.indicator (insideWeight N i w) z) P :=
    integrable_finsetSum _ fun i _ => (hInside i).indicator (hLow i)
  have h := integral_mono_ae hL hR (hall.mono fun z hz => pointwise_good_count N hn C U w z hz)
  have hsub : Integrable (fun z => totalWeight N w z - exteriorWeight N w z) P := hW.sub hE
  rw [integral_const_mul,integral_sub hsub hH,integral_sub hW hE,
    integral_indicator (highEvent_meas N C U hU),
    integral_finsetSum _ (fun i _ => (hInside i).indicator (hLow i))] at h
  simp_rw [integral_indicator (hLow _)] at h
  exact h

#print axioms highEvent_meas
#print axioms pointwise_good_count
#print axioms integrated_good_count
end Unified.Local16.Ancestor14
