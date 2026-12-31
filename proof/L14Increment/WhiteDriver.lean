import L14Increment.Dynamic
import Actual.GaussianJoint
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

variable {φ : ℕ → ℕ} {Z : Ω → Records}

theorem canonical_limit {Y : Ω → Limit.ArrayR} {f : ℕ → Base i → Limit.ArrayR}
    (lim : TendstoInDistribution f atTop Y (fun _ => law i) P)
    (hf : ∀ n ω, canonicalRaw (f n ω) = f n ω) :
    ∀ᵐ ω ∂P, canonicalRaw (Y ω) = Y ω := by
  let E := {x : Limit.ArrayR | canonicalRaw x = x}
  have hc : IsClosed E := isClosed_eq canonical_cont continuous_id
  have hi : ∀ n, law i (f n ⁻¹' E) = 1 := by
    intro n
    rw [show f n ⁻¹' E = univ from eq_univ_of_forall (hf n),measure_univ]
  have he := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto lim.tendsto hc
  have hu : 1 ≤ P (Y ⁻¹' E) := by
    simpa only [Measure.coe_toProbabilityMeasure,
      Measure.map_apply_of_aemeasurable (lim.forall_aemeasurable _) hc.measurableSet,
      Measure.map_apply_of_aemeasurable lim.aemeasurable_limit hc.measurableSet,hi,limsup_const] using he
  rw [← Measure.map_apply_of_aemeasurable lim.aemeasurable_limit hc.measurableSet] at hu
  apply (ae_map_iff lim.aemeasurable_limit hc.measurableSet).mp
  apply ae_iff.mpr
  exact (prob_compl_eq_zero_iff hc.measurableSet).mpr (le_antisymm prob_le_one hu)

variable [F.IsComplete P] [F.IsRightContinuous]
variable {hw : 1/orderedAlpha none ≤ γ ∧ γ < 1}

theorem white_driver {Y : Ω → Tight.State} (hy : Measurable Y)
    (μ : FM) (B : ℕ → MarkedPRM (source none) (law none) (past none))
    (lim : TendstoInDistribution (fun n => stageRecord none hw μ B (φ n))
      atTop Y (fun _ => law none) P)
    (h : RawRealization P F Y) (hl : GridLaw P (Prod.snd ∘ Y)) :
    HasDriver none P F Y := by
  have fix := canonical_limit (lim.continuous_comp continuous_snd) (fun n ω =>
    canonical_fixed (g:=Limit.trace (observed (B (φ n)) (row none (φ n)).layer)
      (Limit.select (row none (φ n)).layer (intensity (source none)))) ω)
  refine ⟨realize_white hy hl h,?_⟩
  filter_upwards [fix,white_array hy hl h] with ω hf he
  exact hf.symm.trans he

theorem Extract.white {R : Rows none hw ν δ} {Q : ProbabilityMeasure Records}
    (e : Extract R Q φ)
    (dx : GridLaw (completion Q) (Prod.snd ∘ Prod.fst ∘ project Q))
    (du : GridLaw (completion Q) (Prod.snd ∘ Prod.snd ∘ project Q)) :
    Nonempty (RecoveredPair none γ ν δ (completion Q) (allPast Q) (project Q)) :=
  e.realize
    (white_driver (hw:=hw) (project_meas Q).fst (ν+δ) R.upperDriver
      (e.2.1.continuous_comp continuous_fst) e.2.2.1 dx)
    (white_driver (hw:=hw) (project_meas Q).snd ν (fun _ => madeDriver (source none))
      (e.2.1.continuous_comp continuous_snd) e.2.2.2 du)

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.canonical_limit
#print axioms SHEUnified.L14Increment.white_driver
#print axioms SHEUnified.L14Increment.Extract.white
