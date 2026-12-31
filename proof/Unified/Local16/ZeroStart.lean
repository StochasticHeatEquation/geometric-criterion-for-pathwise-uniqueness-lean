import Unified.ResolvePoissonTilt
import Unified.RenewFull

open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Gaussian SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace Unified.Local16.Control

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
  {D : MarkedPRM a P F} {u : Paths.Field Ω} {X : Paths.Process Ω} {γ : ℝ}

def positiveProbe : Resolve.Probe where
  f := .ofNormedAddCommGroup (heatKernel 1) (continuous_heatKernel zero_lt_one)
    (heatKernel 1 0) (fun x => by
      rw [Real.norm_of_nonneg (heatKernel_nonneg _ _)]
      exact heatKernel_le_at_zero zero_lt_one x)
  pos := heatKernel_nonneg _
  int := by
    change Integrable (heatKernel 1)
    simpa only [zero_sub,heatKernel_neg] using integrable_heatKernel_sub zero_lt_one 0

theorem positiveProbe_flow {r : ℝ} (hr : 0 < r) (x : ℝ) :
    0 < (positiveProbe.flow r).f x := by
  rw [positiveProbe.flow_apply hr.le,positiveProbe.smooth_def hr]
  have he := integral_heatKernel_mul_heatKernel hr zero_lt_one x 0
  simp only [sub_zero] at he
  exact (heatKernel_pos (add_pos hr zero_lt_one) x).trans_eq he.symm

theorem state_zero_of_test {r : ℝ} (hr : 0 < r) {μ : FiniteMeasure ℝ}
    (he : (positiveProbe.flow r).test μ = 1) : μ = 0 := by
  let f := positiveProbe.flow r
  have hp : pair μ f.f = 0 := neg_eq_zero.mp ((Real.exp_eq_one_iff _).mp he)
  have hi : Integrable f.f (μ : Measure ℝ) := .of_bound f.f.continuous.aestronglyMeasurable
    ‖f.f‖ (ae_of_all _ fun x => f.f.norm_coe_le_norm x)
  have hz := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ f.pos) hi).mp hp
  apply FiniteMeasure.toMeasure_injective
  apply Measure.measure_univ_eq_zero.mp
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [hz] with x hx
  exact False.elim ((positiveProbe_flow hr x).ne' hx)

theorem zero_of_jumpStart (h : Shift.JumpStart D γ (fun _ => 0) X u) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, X T ω = 0 := by
  let r := (T:ℝ)+1
  have hr : (T:ℝ) < r := lt_add_of_pos_right _ zero_lt_one
  let Y := Resolve.tilt X u a.val (a.val*γ) positiveProbe r
  have hz : Y 0 =ᵐ[P] fun _ => (1:ℝ) := by
    filter_upwards [h.1.paths.initial] with ω hω
    simp [Y,Resolve.tilt,Resolve.charge,Resolve.Probe.test,hω,pair,FiniteMeasure.toMeasure_zero]
  have he : (∫ ω, Y T ω ∂P) = 1 := by
    have he' := h.tiltEquation positiveProbe r 0 T (by exact bot_le) hr univ MeasurableSet.univ
    rw [setIntegral_univ,setIntegral_univ] at he'
    exact he'.trans ((integral_congr_ae hz).trans (by simp))
  have hi : Integrable (Y T) P := by
    by_contra ha
    exact zero_ne_one ((integral_undef ha).symm.trans he)
  have hb (ω) : Y T ω ≤ (positiveProbe.flow (r-T)).test (X T ω) := by
    have hn : 0 ≤ Resolve.charge u a.val (a.val*γ) positiveProbe r T ω :=
      integral_nonneg fun _ => Resolve.price_nonneg _ _ _ _ _ _ _
    exact mul_le_of_le_one_right ((positiveProbe.flow _).positive _)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hn))
  have hn : 0 ≤ᵐ[P] fun ω => 1 - Y T ω :=
    ae_of_all _ fun ω => sub_nonneg.mpr ((hb ω).trans ((positiveProbe.flow _).bound _))
  have hzero := (integral_eq_zero_iff_of_nonneg_ae hn ((integrable_const _).sub hi)).mp
    (by rw [integral_sub (integrable_const _) hi,he]; simp)
  filter_upwards [hzero] with ω hω
  have hh : (1:ℝ) = Y T ω := sub_eq_zero.mp hω
  exact state_zero_of_test (sub_pos.mpr hr)
    (le_antisymm ((positiveProbe.flow _).bound _) (hh.trans_le (hb ω)))

end Unified.Local16.Control
