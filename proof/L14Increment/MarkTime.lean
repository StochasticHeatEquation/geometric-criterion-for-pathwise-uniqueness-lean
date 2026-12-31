import L14Increment.Marks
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

abbrev Early (a : Stable.Index) (t : ℝ≥0) := {j : CutIndex // ∀ z ∈ (box a j).carrier, z.1 ≤ t}
abbrev Late (a : Stable.Index) (t : ℝ≥0) := {j : CutIndex // ∀ z ∈ (box a j).carrier, t < z.1}

def firstCounts (a : Stable.Index) (t : ℝ≥0) (c : Counts) (i : Early a t) := c i.val
def lastCounts (a : Stable.Index) (t : ℝ≥0) (c : Counts) (i : Late a t) := c i.val

theorem first_cont (a : Stable.Index) (t : ℝ≥0) : Continuous (firstCounts a t) :=
  continuous_pi fun _ => continuous_apply _

theorem last_cont (a : Stable.Index) (t : ℝ≥0) : Continuous (lastCounts a t) :=
  continuous_pi fun _ => continuous_apply _

theorem first_meas (D : MarkedPRM a P F) (t : ℝ≥0) :
    Measurable[F t] (firstCounts a t ∘ counts D) :=
  @Measurable.of_eval Ω (Early a t) (fun _ => ℕ) (F t) _ _ (fun j => D.past t (box a j.val) j.property)

theorem last_meas (D : MarkedPRM a P F) (t : ℝ≥0) :
    Measurable[futureCounts D.count t] (lastCounts a t ∘ counts D) := by
  apply @Measurable.of_eval Ω (Late a t) (fun _ => ℕ) (futureCounts D.count t) _
  intro j
  exact Measurable.of_comap_le (le_iSup (fun u : {A : Window a // ∀ z ∈ A.carrier, t < z.1} =>
    MeasurableSpace.comap (D.count u.val) inferInstance) ⟨box a j.val,j.property⟩)

def prior (a : Stable.Index) (t : ℝ≥0) (z : Full) :=
  (Records.together t z.1,firstCounts a t z.2.1,firstCounts a t z.2.2)

theorem prior_cont (a : Stable.Index) (t : ℝ≥0) : Continuous (prior a t) :=
  ((Records.continuous t).comp continuous_fst).prodMk
    (((first_cont a t).comp continuous_snd.fst).prodMk
      ((first_cont a t).comp continuous_snd.snd))

end Marked
namespace Rows
variable (R : Rows i hg ν δ)
theorem prior_meas (n : ℕ) (t : ℝ≥0) :
    Measurable[past i t] (prior (source i) t ∘ R.rich n) :=
  (R.recorded n t).prodMk ((first_meas (R.upperDriver n) t).prodMk
    (first_meas (madeDriver (source i)) t))

theorem later_indep (n : ℕ) (t : ℝ≥0) :
    IndepFun (prior (source i) t ∘ R.rich n)
      (lastCounts (source i) t ∘ Prod.fst ∘ Prod.snd ∘ R.rich n) (law i) ∧
    IndepFun (prior (source i) t ∘ R.rich n)
      (lastCounts (source i) t ∘ Prod.snd ∘ Prod.snd ∘ R.rich n) (law i) :=
  ⟨indep_of_indep_of_le ((R.upperDriver n).future t)
      (R.prior_meas n t).comap_le (last_meas (R.upperDriver n) t).comap_le,
    indep_of_indep_of_le ((madeDriver (source i)).future t)
      (R.prior_meas n t).comap_le (last_meas (madeDriver (source i)) t).comap_le⟩

end Rows

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.Marked.last_meas
#print axioms SHEUnified.L14Increment.Rows.later_indep
