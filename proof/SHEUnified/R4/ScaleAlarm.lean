import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

open MeasureTheory Filter Topology Set
open scoped ENNReal
namespace SHEUnified.R4

/-- A uniform bound for the sum of probabilities over scales implies that
almost surely, at all sufficiently fine scales, infinitely many approximants
avoid the large-increment event. The approximation index may already run
through a subsequence fixed by the convergence of the two integrals. -/
theorem escape_scales {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (E : ℕ → ℕ → Set Ω) {C : ℝ≥0∞} (hc : C ≠ ∞)
    (hb : ∀ n K, ∑ k ∈ Finset.range K, P (E k n) ≤ C) :
    ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ∃ᶠ n in atTop, ω ∉ E k n := by
  let B (k m : ℕ) := ⋂ n ≥ m, E k n
  let A (k : ℕ) := ⋃ m, B k m
  have hmono (k) : Monotone (B k) := by
    intro a b hab ω h
    exact mem_iInter.mpr fun n => mem_iInter.mpr fun hn =>
      mem_iInter.mp (mem_iInter.mp h n) (hab.trans hn)
  have hlim (k) : Tendsto (fun m => P (B k m)) atTop (𝓝 (P (A k))) :=
    tendsto_measure_iUnion_atTop (hmono k)
  have hs : (∑' k, P (A k)) ≤ C := by
    rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun K => ?_
    refine le_of_tendsto (tendsto_finsetSum (Finset.range K) (fun k _ => hlim k)) ?_
    refine Eventually.of_forall fun m => le_trans ?_ (hb m K)
    exact Finset.sum_le_sum fun k _ => measure_mono fun ω hw =>
      mem_iInter.mp (mem_iInter.mp hw m) le_rfl
  filter_upwards [ae_eventually_notMem (s := A) (ne_top_of_le_ne_top hc hs)] with ω hw
  refine hw.mono fun k hk => frequently_atTop.mpr fun m => ?_
  by_contra! he
  exact hk (mem_iUnion.mpr ⟨m,mem_iInter.mpr fun n => mem_iInter.mpr fun hn => he n hn⟩)

end SHEUnified.R4
