import Unified.Local16.AncestorEndpoints14
import AncestorWienerAdapter

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology SheTheorem
open Unified Unified.Local16 Unified.Local16.Strong
open scoped NNReal ENNReal ProbabilityTheory
namespace Unified.Local16.Ancestor14
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
open Exterior
 
variable {E : Type} [MeasurableSpace E] [StandardBorelSpace E]
  {ρ : Measure E} [IsProbabilityMeasure ρ] {sol : Family E} {K : Laws E} {f : Reader E}

/-- Only actual transitions i<N-2 are used. We pad the unused tail by
positive unit durations to satisfy the all-time recursion's convenience
domain, without altering any original cut or test. -/
def gridDur (N : ℕ) (t : ℝ≥0) (i : ℕ) : ℝ≥0 :=
  if i < N-2 then Unified.AncestorWiener.gap N t i else 1

theorem actual_gap_pos {N : ℕ} {t : ℝ≥0} (hn : 3 ≤ N)
    (ht : h 3 < (t:ℝ)) {i : ℕ} (hi : i < N-2) : 0 < Unified.AncestorWiener.gap N t i := by
  have hle (j : ℕ) (hj : 3 ≤ j) : (h j).toNNReal ≤ t :=
    Real.toNNReal_le_iff_le_coe.mpr ((anti hj).trans ht.le)
  by_cases hj : i+3 < N
  · rw [Unified.AncestorWiener.gap_interior hj]
    apply tsub_pos_of_lt
    apply NNReal.coe_lt_coe.mp
    rw [NNReal.coe_sub (hle (i+3) (by omega)),NNReal.coe_sub (hle (i+4) (by omega)),
      Real.coe_toNNReal _ (hp _).le,Real.coe_toNNReal _ (hp _).le]
    have hdec : h (i+4) = h (i+3) * (1/2) := by
      unfold h
      rw [show i+4 = i+3+1 by omega,pow_succ]
    linarith [hp (i+3)]
  · have he : i=N-3 := by omega
    subst i
    rw [Unified.AncestorWiener.gap_last hn,tsub_tsub_cancel_of_le (hle N hn)]
    exact Real.toNNReal_pos.mpr (hp N)

theorem gridDur_pos {N : ℕ} {t : ℝ≥0} (hn : 3 ≤ N) (ht : h 3 < (t:ℝ)) (i : ℕ) :
    0 < gridDur N t i := by
  by_cases hi : i < N-2
  · rw [gridDur,if_pos hi]
    exact actual_gap_pos hn ht hi
  · simp [gridDur,hi]

theorem physical_start_pos {t : ℝ≥0} (ht : h 3 < (t:ℝ)) :
    0 < t-(h 3).toNNReal := by
  apply tsub_pos_of_lt
  apply NNReal.coe_lt_coe.mp
  rwa [Real.coe_toNNReal _ (hp _).le]

/-- Exact connection of the independently verified canonical Wiener
route theorem to our real recursive same-driver SPDE label tree. The
sum over bad outside-label routes has no multiplicity factor. -/
theorem original_exterior_gap_budget (hf : RepresentsFamily sol ρ K f) (hh : ReaderHeat ρ f)
    (p : FM × FM) (ho : p.1.toMeasure ≤ p.2.toMeasure) {N : ℕ} {t : ℝ≥0}
    (hn : 3 ≤ N) (ht : h 3 < (t:ℝ)) (y : ℝ) {L : ℝ} (hl : 1 < L)
    (init : ShiftKit ρ f (t-(h 3).toNNReal))
    (kit : ∀ i, ShiftKit ρ f (gridDur N t i))
    {J : Finset ℕ} (hj : ∀ j ∈ J, j < 2^(N-2))
    (hb : ∀ j ∈ J, (N:ℝ)/8 < (Unified.AncestorWiener.outside (N-2) j:ℝ)) :
    ∑ j ∈ J, (∫⁻ z, ∫⁻ x, ((Metric.ball y (r N)).indicator 1) x
      ∂(gap (rowEdge (historySeq (Unified.AncestorWiener.region y L) (gridDur N t) kit
        (initHistory f p (t-(h 3).toNNReal)) init.g (N-2) z) (N-2) j)).toMeasure ∂ρ)
      ≤ ENNReal.ofReal (Real.exp (N - (1/2048:ℝ)*(L-1)^2*N)) * (gap p).toMeasure univ := by
  have hs : 0 < t-(h 3).toNNReal := physical_start_pos ht
  have hm : Measurable ((Metric.ball y (r N)).indicator (1 : ℝ → ℝ≥0∞)) :=
    measurable_const.indicator measurableSet_ball
  have e : ((t-(h 3).toNNReal : ℝ≥0):ℝ) = t-h 3 := by
    rw [NNReal.coe_sub (Real.toNNReal_le_iff_le_coe.mpr ht.le),Real.coe_toNNReal _ (hp 3).le]
  have hsum : ∑ j ∈ J, (∫⁻ z, ∫⁻ x, ((Metric.ball y (r N)).indicator 1) x
      ∂(gap (rowEdge (historySeq (Unified.AncestorWiener.region y L) (gridDur N t) kit
        (initHistory f p (t-(h 3).toNNReal)) init.g (N-2) z) (N-2) j)).toMeasure ∂ρ) =
    ∑ j ∈ J, (∫⁻ z, routeTest (Unified.AncestorWiener.region y L) (gridDur N t) (N-2) j
      ((Metric.ball y (r N)).indicator 1) z ∂diffuse ((t:ℝ)-h 3) (gap p).toMeasure) := by
    apply Finset.sum_congr rfl
    intro j hj'
    have he := initHistory_route_mean hf hh p ho (t-(h 3).toNNReal) hs init
      (Unified.AncestorWiener.region y L) (fun i => (measurableSet_ball :
        MeasurableSet (Unified.AncestorWiener.region y L i)))
      (gridDur N t) (gridDur_pos hn ht) kit (N-2) j (hj j hj') hm
    exact he.trans (by rw [e])
  rw [hsum]
  apply Unified.AncestorWiener.adapter (gap p).toMeasure hn ht.le y hl _ _ _ hj hb
  · intro j q
    rfl
  · intro i hi j q
    rw [routeTest,gridDur,if_pos hi]
    rfl

#print axioms actual_gap_pos
#print axioms gridDur_pos
#print axioms physical_start_pos
#print axioms original_exterior_gap_budget
end Unified.Local16.Ancestor14
