import L14Increment.MarkTime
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
namespace Marked

theorem pass_counts (B : ℕ → MarkedPRM (source i) (law i) (past i))
    {Y : Ω → Counts} (h : TendstoInDistribution (fun n => counts (B n))
      atTop Y (fun _ => law i) P) :
    P.map Y = (law i).map (counts (madeDriver (source i))) := by
  let e := counts (madeDriver (source i))
  have m : Measurable e := counts_meas _
  have : IsProbabilityMeasure ((law i).map e) := ⟨by rw [Measure.map_apply m MeasurableSet.univ,preimage_univ,measure_univ]⟩
  have : IsProbabilityMeasure (P.map Y) := ⟨by rw [Measure.map_apply_of_aemeasurable h.aemeasurable_limit MeasurableSet.univ,preimage_univ,measure_univ]⟩
  let p := ((law i).map e).toProbabilityMeasure
  let q := (P.map Y).toProbabilityMeasure
  have lim : Tendsto (fun _ : ℕ => p) atTop (𝓝 q) :=
    by
      refine h.tendsto.congr' (Eventually.of_forall fun n => ?_)
      apply ProbabilityMeasure.toMeasure_injective
      exact counts_law (B n)
  have he : q = p := tendsto_nhds_unique lim tendsto_const_nhds
  exact congrArg (fun z : ProbabilityMeasure Counts => (z : Measure Counts)) he

end Marked
namespace Rows
variable (R : Rows i hg ν δ) {φ : ℕ → ℕ} {Z : Ω → Full}

theorem rich_laws (h : TendstoInDistribution (fun n => R.rich (φ n)) atTop Z (fun _ => law i) P) :
    P.map (Prod.fst ∘ Prod.snd ∘ Z) = (law i).map (counts (madeDriver (source i))) ∧
    P.map (Prod.snd ∘ Prod.snd ∘ Z) = (law i).map (counts (madeDriver (source i))) :=
  ⟨pass_counts (i:=i) (fun n => R.upperDriver (φ n))
      (h.continuous_comp continuous_snd.fst),
    pass_counts (i:=i) (fun _ => madeDriver (source i))
      (h.continuous_comp continuous_snd.snd)⟩
end Rows

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.Marked.pass_counts
#print axioms SHEUnified.L14Increment.Rows.rich_laws
