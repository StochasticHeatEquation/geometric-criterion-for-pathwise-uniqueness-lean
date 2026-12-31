import L14Increment.Link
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

variable {φ : ℕ → ℕ} {Z : Ω → Full}
variable {hs : 1/orderedAlpha (some a) ≤ γ ∧ γ < 1}

theorem rich_link (R : Rows (some a) hs ν δ) (h : ReadLaw a) (hφ : StrictMono φ)
    (lim : TendstoInDistribution (fun n => R.rich (φ n)) atTop Z (fun _ => law (some a)) P) :
    Linked a P (Prod.fst ∘ Prod.snd ∘ Z) (Prod.fst ∘ Prod.fst ∘ Z) ∧
    Linked a P (Prod.snd ∘ Prod.snd ∘ Z) (Prod.snd ∘ Prod.fst ∘ Z) :=
  ⟨link a h (fun n => R.upperDriver (φ n)) hφ
      (lim.continuous_comp (continuous_snd.fst.prodMk continuous_fst.fst.snd)),
    link a h (fun _ => madeDriver a) hφ
      (lim.continuous_comp (continuous_snd.snd.prodMk continuous_fst.snd.snd))⟩

end Rows

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.Rows.rich_link
