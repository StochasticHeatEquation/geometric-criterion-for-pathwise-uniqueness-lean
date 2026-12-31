import L14Increment.Dynamic
import Unified.CoupleJumpLaw
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Stable
open scoped Topology NNReal ENNReal
namespace SHEUnified.L14Increment
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Stable.Index}
open SHEClosed.Actual SHEClosed.Actual.Driven
variable {k : ℕ} {γ α s M : ℝ} {T : ℝ≥0}
  {μ ν : FiniteMeasure ℝ}

open Unified.Mild
open scoped BoundedContinuousFunction
variable {N : ℕ} {t : ℝ≥0} {r : ℝ} {g : Test} {x u : Paths.Field Ω} {p : Control F}

open Tight Local17.Physical PathSpace
variable {i : Option Stable.Index} {δ : FiniteMeasure ℝ}
    {hg : 1/orderedAlpha i ≤ γ ∧ γ < 1}

namespace Marked
open Unified.Couple

abbrev CutIndex := JumpIndex × Option (ℚ × Bool)
abbrev Counts := CutIndex → ℕ

def box (a : Stable.Index) : CutIndex → Window a
  | (j,none) => jumpCell a j
  | (j,some (r,false)) => (jumpCell a j).take {z | z.1 ≤ (r:ℝ).toNNReal}
      (measurableSet_le measurable_fst measurable_const)
  | (j,some (r,true)) => (jumpCell a j).take {z | (r:ℝ).toNNReal < z.1}
      (measurableSet_lt measurable_const measurable_fst)

def counts (D : MarkedPRM a P F) (ω : Ω) : Counts := fun j => D.count (box a j) ω

theorem counts_meas (D : MarkedPRM a P F) : Measurable (counts D) :=
  measurable_pi_iff.mpr fun _ => D.measurable _

theorem counts_law (D : MarkedPRM a P F) :
    P.map (counts D) = (sourceLaw a).map (counts (madeDriver a)) :=
  jumpCount_law D (madeDriver a) (box a)

theorem counts_tight (D : ℕ → MarkedPRM a P F) :
    TightRV (fun _ => P) (fun n => counts (D n)) := by
  have ht := isTightMeasureSet_singleton (μ:=(sourceLaw a).map (counts (madeDriver a)))
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at ht
  intro ε hε
  obtain ⟨K,hK,hm⟩ := ht ε hε
  refine ⟨K,hK,fun n => ?_⟩
  change P (counts (D n) ⁻¹' Kᶜ) ≤ ε
  rw [← Measure.map_apply (counts_meas (D n)) hK.measurableSet.compl,counts_law]
  exact hm _ (mem_singleton _)

abbrev Full := Records × Counts × Counts
end Marked
open Marked

namespace Rows
variable (R : Rows i hg ν δ)

def rich (n : ℕ) (ω : Base i) : Full :=
  (R.record n ω,counts (R.upperDriver n) ω,counts (madeDriver (source i)) ω)

theorem rich_meas (n : ℕ) : Measurable (R.rich n) :=
  (R.record_meas n).prodMk ((counts_meas _).prodMk (counts_meas _))

theorem rich_tight : TightRV (fun _ => law i) R.rich :=
  R.record_tight.pair ((counts_tight R.upperDriver).pair
    (counts_tight (fun _ => madeDriver (source i))))

set_option synthInstance.maxSize 640 in
theorem rich_subseq :
    ∃ (Q : ProbabilityMeasure Full) (φ : ℕ → ℕ), StrictMono φ ∧
      TendstoInDistribution (fun n => R.rich (φ n)) atTop id (fun _ => law i) (Q : Measure Full) :=
  TightRV.subseq (Rows.rich_tight R) R.rich_meas

end Rows

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.Marked.counts_law
#print axioms SHEUnified.L14Increment.Marked.counts_tight
#print axioms SHEUnified.L14Increment.Rows.rich_subseq
