import L14Increment.JointAE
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

variable {φ : ℕ → ℕ}

def anchor (a : Stable.Index) (n : ℕ) (ω : Source a) :=
  (counts (madeDriver a) ω,Limit.raw (madeDriver a) (row (some a) n).layer ω)

theorem anchor_meas (a : Stable.Index) (n : ℕ) : Measurable (anchor a n) :=
  (counts_meas _).prodMk (raw_meas _ _)

theorem link (a : Stable.Index) (h : ReadLaw a)
    (B : ℕ → MarkedPRM a (sourceLaw a) (sourceFiltration a))
    (hφ : StrictMono φ) {C : Ω → Counts} {Y : Ω → Tight.State}
    (hl : TendstoInDistribution (fun n ω =>
      (counts (B n) ω,Limit.raw (B n) (row (some a) (φ n)).layer ω))
      atTop (fun ω => (C ω,(Y ω).2)) (fun _ => sourceLaw a) P) :
    Linked a P C Y := by
  let D := madeDriver a
  let g := fun ω => (counts D ω,Limit.stable D ω)
  have mg : Measurable g := (counts_meas D).prodMk (stable_meas D)
  obtain ⟨ψ,hψ,ha⟩ := joint_ae
    (f:=fun n => Limit.raw D (row (some a) (φ n)).layer) (g:=Limit.stable D)
    (stable_coordinate (fun n => by omega) (prog hφ) D)
  have hi : TendstoInDistribution (fun n => anchor a (φ (ψ n))) atTop
      g (fun _ => sourceLaw a) (sourceLaw a) :=
    tendstoInDistribution_of_ae_tendsto (fun n => (anchor_meas _ _).aemeasurable)
      mg.aemeasurable (ha.mono fun _ e => tendsto_const_nhds.prodMk_nhds e)
  have hj : TendstoInDistribution (fun n => anchor a (φ (ψ n))) atTop
      (fun ω => (C ω,(Y ω).2)) (fun _ => sourceLaw a) P := by
    refine ⟨fun n => (anchor_meas _ _).aemeasurable,hl.aemeasurable_limit,?_⟩
    refine (hl.tendsto.comp hψ.tendsto_atTop).congr' (Eventually.of_forall fun n => ?_)
    apply ProbabilityMeasure.toMeasure_injective
    exact h (B (ψ n)) (φ (ψ n))
  exact tendstoInDistribution_unique _ hj hi

end Marked

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.Marked.link
