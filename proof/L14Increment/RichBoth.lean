import L14Increment.RichPast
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

set_option synthInstance.maxSize 640
open Marked
namespace Rows

variable (R : Rows i hg ν δ) {φ : ℕ → ℕ} {Z : Ω → Full}

theorem rich_increments (n : ℕ) (t : ℝ≥0) :
    IndepFun (prior (source i) t ∘ R.rich n)
      (afterCut t ∘ Prod.fst ∘ Prod.fst ∘ R.rich n) (law i) ∧
    IndepFun (prior (source i) t ∘ R.rich n)
      (afterCut t ∘ Prod.snd ∘ Prod.fst ∘ R.rich n) (law i) := by
  have past_le := (R.prior_meas n t).comap_le.trans (le_aug (law i) (past i t))
  exact ⟨indep_of_indep_of_le (aug_indep ((R.upperDriver n).future t)) past_le
      (record_future i hg (ν+δ) R.upperDriver n t).comap_le,
    indep_of_indep_of_le (aug_indep ((madeDriver (source i)).future t)) past_le
      (record_future i hg ν (fun _ => madeDriver (source i)) n t).comap_le⟩

theorem rich_both [P.IsComplete] (hz : Measurable Z)
    (lim : TendstoInDistribution (fun n => R.rich (φ n)) atTop Z (fun _ => law i) P) :
    RawRealization P (usual P (history (source i) hz)) (Prod.fst ∘ Prod.fst ∘ Z) ∧
    RawRealization P (usual P (history (source i) hz)) (Prod.snd ∘ Prod.fst ∘ Z) := by
  constructor
  · refine Marked.realize hz hz.fst.fst
      (fun s => (observation (source i) Z s).fst.fst.comap_le) ?_
    intro s
    exact pass_factor (prior_cont (source i) s) ((after_cont s).comp continuous_fst.fst)
      lim (fun n => (R.rich_increments (φ n) s).1)
  · refine Marked.realize hz hz.fst.snd
      (fun s => (observation (source i) Z s).fst.snd.comap_le) ?_
    intro s
    exact pass_factor (prior_cont (source i) s) ((after_cont s).comp continuous_fst.snd)
      lim (fun n => (R.rich_increments (φ n) s).2)

theorem rich_recover [P.IsComplete] (hz : Measurable Z) (hφ : StrictMono φ)
    (lim : TendstoInDistribution (fun n => R.rich (φ n)) atTop Z (fun _ => law i) P)
    (dx : HasDriver i P (usual P (history (source i) hz)) (Prod.fst ∘ Prod.fst ∘ Z))
    (du : HasDriver i P (usual P (history (source i) hz)) (Prod.snd ∘ Prod.fst ∘ Z)) :
    Nonempty (RecoveredPair i γ ν δ P (usual P (history (source i) hz)) (Prod.fst ∘ Z)) :=
  R.recover hφ (lim.continuous_comp continuous_fst)
    (R.rich_both hz lim).1 (R.rich_both hz lim).2 dx du

end Rows

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.Rows.rich_increments
#print axioms SHEUnified.L14Increment.Rows.rich_both
#print axioms SHEUnified.L14Increment.Rows.rich_recover
