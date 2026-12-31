import Unified.Local17.HeatProbe
import Unified.Local17.KilledZoom
import Mathlib.Probability.Kernel.Composition.MapComap

/-! SignedIdentity.zoomLaw, Replacement.focus and ZoomTransition.unitQ
(24c8b2aa), with the input and output restricted to the nonzero state
space. No Borel identification for the topology of finite measures is used. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped Topology ENNReal NNReal

noncomputable section
namespace Unified.Local17.Physical

abbrev Law := ℝ≥0 → Kernel FM FM

def focus (b k x : ℝ) (ν : FM) : FM :=
  ⟨ENNReal.ofReal (b ^ (-k-1/2)) •
    (ν : Measure ℝ).map (fun z => (z-x)/Real.sqrt b), by
      refine ⟨?_⟩
      rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩

theorem focus_meas (b k x : ℝ) : Measurable (focus b k x) := by
  have m : Measurable (fun ν : FM => (ν : Measure ℝ)) := measurable_subtypeVal
  have a := (Measure.measurable_map (fun z : ℝ => (z-x)/Real.sqrt b) (by fun_prop)).comp m
  have f : Measurable (fun ν : FM => (focus b k x ν : Measure ℝ)) := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    exact measurable_const.mul ((Measure.measurable_coe hs).comp a)
  exact f.subtype_mk

@[simp] theorem focus_zero (b k x : ℝ) : focus b k x 0 = 0 := by
  apply Subtype.ext
  change ENNReal.ofReal (b ^ (-k-1/2)) •
    (0 : Measure ℝ).map (fun z => (z-x)/Real.sqrt b) = 0
  simp

@[simp] theorem moment_zero (t : ℝ) : moment 0 t = 0 := by
  change (∫ z, heatKernel t z ∂(0 : Measure ℝ)) = 0
  simp

theorem nonzero_meas : MeasurableSet {ν : FM | ν ≠ 0} := by
  have e : {ν : FM | ν ≠ 0} = {ν | 0 < moment ν 1} := by
    ext ν
    exact ⟨fun h => moment_pos ⟨ν,h⟩ zero_lt_one, fun h e => by
      change 0 < moment ν 1 at h
      rw [e, moment_zero] at h
      exact lt_irrefl _ h⟩
  rw [e]
  exact measurableSet_lt measurable_const (moment_meas zero_lt_one)

theorem restore_meas {f : State → ℝ} (mf : Measurable f) :
    Measurable (restoreZero 0 f) := by
  apply measurable_of_restrict_of_restrict_compl nonzero_meas
  · rw [show {ν : FM | ν ≠ 0}.domRestrict (restoreZero 0 f) = f from
      funext (restoreZero_val f)]
    exact mf
  · have e : ({ν : FM | ν ≠ 0}ᶜ).domRestrict (restoreZero 0 f) = fun _ => 0 := by
      funext ν
      have h : ν.val = 0 := by simpa using ν.property
      exact (congrArg (restoreZero 0 f) h).trans (restoreZero_zero _)
    rw [e]
    exact measurable_const

def transition (K : Law) (k b : ℝ) : Kernel State State :=
  (((K (1-b).toNNReal).map (focus b k 0)).comap Subtype.val measurable_subtypeVal).comapRight
    (MeasurableEmbedding.subtypeVal nonzero_meas)

variable {K : Law} {k b : ℝ}

theorem killed (K : Law) (k b : ℝ) : KilledZoom 0 K focus k b (transition K k b) := by
  intro μ
  rw [transition, Kernel.comapRight_apply, Kernel.comap_apply, Kernel.map_apply _ (focus_meas _ _ _)]
  exact map_comap_subtypeVal nonzero_meas _

theorem subprob (prob : ∀ μ : State, K (1-b).toNNReal μ.val univ = 1)
    (k : ℝ) (μ : State) : transition K k b μ univ ≤ 1 := by
  have h := congrArg (fun m : Measure FM => m univ) (killed K k b μ)
  simp only [Measure.map_apply measurable_subtypeVal MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply MeasurableSet.univ, univ_inter] at h
  rw [h, Measure.map_apply (focus_meas _ _ _) nonzero_meas]
  exact (measure_mono (subset_univ _)).trans_eq (prob μ)

theorem read_act {f : State → ℝ} (mf : Measurable f) (μ : State) :
    readQ K focus k b (restoreZero 0 f) μ.val = act (transition K k b) f μ := by
  have m := restore_meas mf
  have h : ∀ ν, ν ∉ {x : FM | x ≠ 0} → restoreZero 0 f ν = 0 := by
    intro ν h
    rw [show ν = 0 by simpa using h, restoreZero_zero]
  have e : (∫ ν, restoreZero 0 f ν ∂(transition K k b μ).map Subtype.val) =
      act (transition K k b) f μ := by
    rw [integral_map measurable_subtypeVal.aemeasurable m.aestronglyMeasurable]
    simp only [restoreZero_val, act]
  rw [killed K k b μ, setIntegral_eq_integral_of_forall_compl_eq_zero h,
    integral_map (focus_meas _ _ _).aemeasurable m.aestronglyMeasurable] at e
  exact e

end Unified.Local17.Physical
