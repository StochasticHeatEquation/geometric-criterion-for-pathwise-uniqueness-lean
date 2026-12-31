import L14Increment.Averages
import Unified.BridgeLimitPath
import Unified.Local18.FlowCadlag
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Stable
open scoped Topology NNReal ENNReal
namespace SHEUnified.L14Increment
variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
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

set_option synthInstance.maxSize 1200

namespace Passage

/-- Jointly measurable, bounded modification with the very same values
    at every time on a single set of full probability. -/
theorem joint_version {V : ℝ≥0 → Ω → ℝ} (h : ∀ t, Measurable (V t))
    (h01 : ∀ t ω, V t ω ∈ Icc (0:ℝ) 1)
    (hc : ∀ᵐ ω ∂P, IsRightContinuous (fun t => V t ω)) :
    ∃ W : ℝ → Ω → ℝ, ProcessTest W ∧
      (∀ ω, IsRightContinuous (fun t => W t ω)) ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ, W t ω = V t.toNNReal ω := by
  classical
  let S := {ω | IsRightContinuous (fun t => V t ω)}
  obtain ⟨G,hg,hgs,hgfull⟩ := exists_measurable_superset_of_null
    (show P Sᶜ = 0 from mem_ae_iff.mp hc)
  let K (t : ℝ≥0) := Gᶜ.indicator (V t)
  have hm (t) : Measurable (K t) := (h t).indicator hgs.compl
  have hr (ω : Ω) : IsRightContinuous (fun t => K t ω) := by
    by_cases hh : ω ∈ Gᶜ
    · simp only [K,indicator_of_mem hh]
      exact (show ω ∈ S from by by_contra e; exact hh (hg e))
    simp only [K,indicator_of_notMem hh]
    exact continuous_const.isCadlag.isRightContinuous
  have m := BridgeLimit.joint_of_right hm hr
  refine ⟨fun t => K t.toNNReal,⟨m.comp (measurable_fst.real_toNNReal.prodMk measurable_snd),?_⟩,
    ?_,?_⟩
  · intro t ω
    by_cases he : ω ∈ Gᶜ
    · simp only [K,indicator_of_mem he]
      exact h01 _ _
    simp only [K,indicator_of_notMem he]
    exact ⟨le_rfl,zero_le_one⟩
  · intro ω t
    by_cases ht : t < 0
    · have eq : (fun s : ℝ => K s.toNNReal ω) =ᶠ[𝓝 t] (fun _ => K 0 ω) := by
        filter_upwards [gt_mem_nhds ht] with s hs
        rw [Real.toNNReal_of_nonpos hs.le]
      exact (continuousAt_const.congr eq.symm).continuousWithinAt
    have hpos := le_of_not_gt ht
    refine (hr ω t.toNNReal).comp (show ContinuousWithinAt Real.toNNReal (Ioi t) t from (by fun_prop : Continuous Real.toNNReal).continuousWithinAt) ?_
    intro u hu
    change t.toNNReal < u.toNNReal
    rwa [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hpos,
      Real.coe_toNNReal _ (hpos.trans (le_of_lt hu))]
  · filter_upwards [measure_eq_zero_iff_ae_notMem.mp hgfull] with ω he t
    exact indicator_of_mem (show ω ∈ Gᶜ from he) _

end Passage

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.Passage.joint_version
