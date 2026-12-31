import Unified.ResolveWalshPositive
import Unified.ResolveFlowHeat
import Unified.ResolveChargeWhite

/-! Gaussian Laplace tilt for a backward heat probe on the original
filtered probability space. -/
open MeasureTheory ProbabilityTheory SheTheorem Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Shift
open Gaussian Resolve
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {γ : ℝ} {u : Paths.Field Ω}
    {ξ : Ω → FiniteMeasure ℝ} {X : Paths.Process Ω}

theorem WhiteStart.tiltEquation (h : WhiteStart W γ ξ X u) :
    Resolve.TiltEquation P F X u 2 (2 * γ) := by
  intro f r s t hst ht A hA
  let D := fun ω => pair (ξ ω) (f.flow r).f
  let H := integrand γ u (fun p => (f.flow (r-p.1)).f p.2)
  have hd : Measurable[F 0] D := (f.flow r).pair_measurable.comp h.1.paths.initial_measurable
  have hp : PredictableField F H := predictable_integrand h.1.paths.predictable γ (f.flow_good r).1
  have hl : LocallySquareIntegrable P H := (Regular.white_input h.1).testLocal (f.flow_good r)
  have he (v : ℝ≥0) (hv : v ≤ t) : ∀ᵐ ω ∂P,
      pair (X v ω) (f.flow (r-v)).f = D ω + Real.sqrt 2 * localIntegral W hp hl v ω := by
    have hvr := (NNReal.coe_le_coe.mpr hv).trans_lt ht
    obtain ⟨hj,hjl,hw⟩ := h.1.terminal v (f.flow (r-v)).f (f.flow (r-v)).int
    have eq : integrand γ u (Mild.backward v v (f.flow (r-v)).f) =
        stopField (fun _ => (v:WithTop ℝ≥0)) H := by
      rw [f.flow_backward hvr]
      funext z ω y
      simp only [integrand,Mild.onTime,stopField,H,WithTop.coe_le_coe,indicator,mem_Ioc]
      split_ifs <;> simp
    filter_upwards [hw,walsh_match W hp hl v hj hjl eq] with ω hw' hw''
    rw [hw',f.flow_heat hvr,hw'']
  have hb := walsh_bound W hp hl (D:=D) (T:=t) fun v hv =>
    (he v hv).mono fun ω hω => ((f.flow (r-v)).pair_nonneg (X v ω)).trans_eq hω
  have hy (v : ℝ≥0) (hv : v ≤ t) :
      tilt X u 2 (2*γ) f r v =ᵐ[P] walshValue W hp hl D v := by
    filter_upwards [he v hv,charge_white h f r v] with ω hw hc
    rw [tilt,Probe.test,← Real.exp_add,hw,← hc,walshValue,WalshExp.logValue]
    congr 1
    ring
  exact (integral_congr_ae (ae_restrict_of_ae (hy t le_rfl))).trans
    ((walsh_mart W hp hl hd hb hst le_rfl hA).trans
      (integral_congr_ae (ae_restrict_of_ae (hy s hst))).symm)

end Unified.Shift
#print axioms Unified.Shift.WhiteStart.tiltEquation
