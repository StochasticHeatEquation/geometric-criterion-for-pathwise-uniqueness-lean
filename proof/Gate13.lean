import Join12
import Band12
import Unified.DotTakeover.NGL.Density
import Unified.DotTakeover.StableFourPhysical
import Unified.AbsorptionLimit
import Unified.Compensator
open MeasureTheory Set Filter ProbabilityTheory Unified.Theory09 SheTheorem Unified.Theory08 CertSign SHEUnified.R1
open scoped NNReal ENNReal Topology
noncomputable section
namespace Gen.Par.Physical
variable {Ω : Type} [M : MeasurableSpace Ω] {F : Filtration ℝ≥0 M}
    {X : Unified.Paths.Process Ω} {u : Unified.Paths.Field Ω}
    {a j γ α : ℝ} {T : ℝ≥0} {D : PathData Ω} {μ : Measure Ω} {ν : FiniteMeasure ℝ}
set_option maxHeartbeats 480000
set_option maxRecDepth 6000

variable [IsProbabilityMeasure μ] [F.IsRightContinuous] [F.IsComplete μ]
    (path : Unified.Paths.PathData μ F α ν X u)
    (law : ∀ᵐ o ∂μ, Realized D X u a j T o)
    (ha : 0 < a) (hj : 0 ≤ j)
include path law ha hj
theorem end_eq (i : ℕ) (t : ℝ≥0) :
    ∀ᵐ o ∂μ, (endTime (shapeStop X u a j (i+1) T t) t o : ℝ) = min (t:ℝ) (stop D i o) := by
  filter_upwards [law] with o ho
  have e := endTime_eq (σ := shapeStop X u a j (i+1) T t) (t := t)
    (fun _ => min_le_left ..) o
  rw [stop_eq o (realize ho ha hj).1 path.predictable hj i t] at e
  rw [WithTop.coe_injective e]
  rfl

theorem gate_int (i : ℕ) (G : Ω × ℝ → ℝ)
    (hg : Integrable G (stopped μ (shapeStop X u a j (i+1) T T))) :
    Integrable (Function.uncurry (gate (stop D i) (fun s o => G (o,s)))) (ST μ D.T) := by
  let σ := shapeStop X u a j (i+1) T T
  let E := {p : Ω × ℝ | 0 < p.2 ∧ (p.2.toNNReal : WithTop ℝ≥0) ≤ σ p.1}
  have hs : IsStoppingTime F σ := shapeStop_time path ha j (i+1) T T
  have hm : MeasurableSet E :=
    (measurableSet_lt (measurable_const (a := (0:ℝ))) measurable_snd).inter (cut_measurable hs)
  rw [stopped_as_restrict hs] at hg
  have h0 : Integrable (E.indicator G ∘ Prod.swap) (ST μ D.T) :=
    ((integrable_indicator_iff hm).mpr hg).swap.mono_measure
      (Measure.prod_mono Measure.restrict_le_self le_rfl)
  let U := {p : ℝ × Ω | p.1 < stop D i p.2}
  have hu : MeasurableSet U := measurableSet_lt measurable_fst ((stop_meas D i).comp measurable_snd)
  apply (h0.indicator hu).congr
  have ht : ∀ᵐ p ∂ST μ D.T, p.1 ∈ Ioc 0 D.T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  have hw : ∀ᵐ p ∂ST μ D.T, Realized D X u a j T p.2 :=
    Measure.quasiMeasurePreserving_snd.ae law
  filter_upwards [ht,hw] with p hp ho
  by_cases h : p.1 < stop D i p.2
  · have e : p.swap ∈ E := by
      refine ⟨hp.1,?_⟩
      dsimp only [σ,Prod.swap]
      rw [stop_eq p.2 (realize ho ha hj).1 path.predictable hj i T,WithTop.coe_le_coe,
        Real.toNNReal_le_iff_le_coe]
      exact le_min (hp.2.trans_eq ho.horizon) h.le
    rw [indicator_of_mem (show p ∈ U from h),Function.comp_apply,indicator_of_mem e]
    exact (if_pos h).symm
  · rw [indicator_of_notMem (show p ∉ U from h)]
    exact (if_neg h).symm
