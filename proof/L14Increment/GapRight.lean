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

theorem test_quotient (f : Resolve.Probe) {X U Z : FM} (h : X = U + Z) :
    f.test Z = f.test X / f.test U := by
  have hi (A : FM) : Integrable f.f (A : Measure ℝ) := f.f.integrable _
  rw [h,Resolve.Probe.test,Resolve.Probe.test,Resolve.Probe.test,Gaussian.pair,
    Gaussian.pair,Gaussian.pair,FiniteMeasure.toMeasure_add,integral_add_measure (hi U) (hi Z),
    ← Real.exp_sub]
  congr 1
  ring

theorem flow_right (f : Resolve.Probe) (r : ℝ) {X U Z : ℝ≥0 → FM}
    (hx : IsCadlag X) (hu : IsCadlag U) (h : ∀ t, X t = U t + Z t) :
    IsRightContinuous (fun t : ℝ≥0 => (f.flow (r-t)).test (Z t)) := by
  have eq : (fun t : ℝ≥0 => (f.flow (r-t)).test (Z t)) =
      (fun t : ℝ≥0 => (f.flow (r-t)).test (X t)) /
      (fun t : ℝ≥0 => (f.flow (r-t)).test (U t)) :=
    funext fun t => test_quotient _ (h t)
  rw [eq]
  exact (Local18.flow_cadlag f r hx).isRightContinuous.div
    (Local18.flow_cadlag f r hu).isRightContinuous (fun _ => Real.exp_ne_zero _)

theorem primitive {p : ℝ → ℝ}
    (h : ∀ T : ℝ≥0, IntegrableOn p (Ioc (0:ℝ) (T:ℝ))) :
    Continuous (fun t : ℝ≥0 => ∫ z in Ioc (0:ℝ) (t:ℝ), p z) := by
  have eq : (fun t : ℝ≥0 => ∫ z in Ioc (0:ℝ) (t:ℝ), p z) =
      (fun t : ℝ≥0 => ∫ z in (0:ℝ)..(t:ℝ), p z) :=
    funext fun t => (intervalIntegral.integral_of_le t.coe_nonneg).symm
  rw [eq]
  apply continuous_iff_continuousAt.mpr
  intro t
  let T := t + 1
  have ht : (t:ℝ) < T := NNReal.coe_lt_coe.mpr (lt_add_one t)
  have it := (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mpr (h T)
  have c := intervalIntegral.continuousOn_primitive_interval' it
    (a:=(0:ℝ)) (by rw [uIcc_of_le T.coe_nonneg]; exact ⟨le_rfl,T.coe_nonneg⟩)
  rw [uIcc_of_le T.coe_nonneg] at c
  have hlim : Tendsto NNReal.toReal (𝓝 t) (𝓝[Icc 0 (T:ℝ)] (t:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨NNReal.continuous_coe.tendsto _,
      ((NNReal.continuous_coe.tendsto t).eventually (gt_mem_nhds ht)).mono fun u hu =>
        ⟨u.coe_nonneg,hu.le⟩⟩
  exact (c t ⟨t.coe_nonneg,ht.le⟩).tendsto.comp hlim

end Passage

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.Passage.test_quotient
#print axioms SHEUnified.L14Increment.Passage.flow_right
#print axioms SHEUnified.L14Increment.Passage.primitive
