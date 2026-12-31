import Unified.Local16.UniformClockRootPaths
import Unified.ResolveWalsh
import Unified.MildIdentities
/- A deterministic-start backward tilt for the actual weak operator.
   The price field need not represent the state. The arguments follow
   MildIdentities, ResolveChargeWhite, ResolveWalsh, ResolvePoissonFlow
   and ResolvePoissonTilt with the driver unchanged. -/
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace SheTheorem
open Unified Unified.Resolve Unified.Mild
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace SHEUnified.Group12.ExcessTilt
universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {X : Paths.Process Ω} {μ : FiniteMeasure ℝ} {u : Paths.Field Ω}
    {γ : ℝ} {W : WhiteNoise P F} {e : Stable.Index} {D : Stable.MarkedPRM e P F}
    {I : ℝ≥0 → Ω → ℝ} {t T : ℝ≥0} {r : ℝ} {f : Probe}

open Unified.Gaussian
theorem white_terminal (h : Gaussian.RootInput W γ μ X u)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω)) (hi₀ : ∀ᵐ ω ∂P, X 0 ω = μ) (T : ℝ≥0) (f : ℝ →ᵇ ℝ) (hf : Integrable f) :
    ∃ (hH : PredictableField F (integrand γ u (backward T T f)))
      (hL : LocallySquareIntegrable P (integrand γ u (backward T T f))),
      ∀ᵐ ω ∂P, pair (X T ω) f = pair μ (heat f T) +
        Real.sqrt 2 * localIntegral W hH hL T ω := by
  obtain ⟨J,op,hJ⟩ := h.operator T
  have he := op.terminal hc hi₀ f hf
  obtain ⟨i,j,hij⟩ := hJ (backward T T f) (backward_good T T f)
  refine ⟨i,j,?_⟩
  filter_upwards [he,hij] with ω hw hj
  rw [← hj]
  exact hw

open Real in
omit [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P] in
private theorem energy_eq {H : ℝ≥0 → Ω → ℝ → ℝ} (hh : PredictableField F H) (ω : Ω)
    (t : ℝ≥0) (hw : pathEnergy H t ω ≠ ∞) : (pathEnergy H t ω).toReal =
      ∫ s in Ioc (0:ℝ) (t:ℝ), ∫ x, H s.toNNReal ω x ^ 2 := by
  have hm : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => H p.1.1 p.1.2 p.2) :=
    Measurable.mono hh
      (MeasurableSpace.prod_mono (predictable_le_ambient F) le_rfl) le_rfl
  have hf : Measurable (fun p : ℝ × ℝ => H p.1.toNNReal ω p.2 ^ 2) :=
    (hm.comp (((measurable_fst.real_toNNReal).prodMk measurable_const).prodMk measurable_snd)).pow_const _
  have he : Measurable (spatialEnergy H ω) := hf.eNorm.lintegral_prod_right'
  change (pathEnergy H t ω).toReal = _
  rw [pathEnergy,← integral_toReal he.aemeasurable (ae_lt_top he hw)]
  apply integral_congr_ae
  filter_upwards with s
  have hm' : Measurable (fun x => H s.toNNReal ω x ^ 2) :=
    hf.comp (measurable_const.prodMk measurable_id)
  rw [spatialEnergy, show (∫⁻ x, ‖H s.toNNReal ω x ^ 2‖ₑ).toReal =
      ∫ x, H s.toNNReal ω x ^ 2 by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
        hm'.aestronglyMeasurable]
      simp only [Real.eNorm_of_nonneg (sq_nonneg _)]]

open Real in
private theorem charge_aux (h : Gaussian.RootInput W γ μ X u) (φ : Mild.Test) (hφ : Mild.Good φ) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, (pathEnergy (integrand γ u φ) t ω).toReal =
      ∫ s in Ioc (0:ℝ) (t:ℝ), ∫ x, φ (s.toNNReal,x) ^ (2:ℝ) * (u s.toNNReal ω x : ℝ)^(2*γ) := by
  filter_upwards [h.testLocal hφ t] with ω hw
  rw [energy_eq (predictable_integrand h.predictable γ hφ.1) ω t hw]
  apply integral_congr_ae
  filter_upwards with s
  apply integral_congr_ae
  filter_upwards with x
  simp only [integrand,mul_pow,rpow_two,mul_comm (2:ℝ) γ,
    rpow_mul (NNReal.coe_nonneg _)]

theorem root_charge_white (h : Gaussian.RootInput W γ μ X u) (f : Probe) (r : ℝ) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, (pathEnergy (integrand γ u (fun p => (f.flow (r-p.1)).f p.2)) t ω).toReal =
      charge u 2 (2*γ) f r t ω :=
  charge_aux h _ (f.flow_good r) t

theorem root_white_tilt (h : Gaussian.RootInput W γ μ X u)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω)) (hi₀ : ∀ᵐ ω ∂P, X 0 ω = μ) :
    Resolve.TiltEquation P F X u 2 (2 * γ) := by
  intro f r s t hst ht A hA
  let D := fun _ : Ω => pair μ (f.flow r).f
  let H := integrand γ u (fun p => (f.flow (r-p.1)).f p.2)
  have hd : Measurable[F 0] D := measurable_const
  have hp : PredictableField F H := predictable_integrand h.predictable γ (f.flow_good r).1
  have hl : LocallySquareIntegrable P H := h.testLocal (f.flow_good r)
  have he (v : ℝ≥0) (hv : v ≤ t) : ∀ᵐ ω ∂P,
      pair (X v ω) (f.flow (r-v)).f = D ω + Real.sqrt 2 * localIntegral W hp hl v ω := by
    have hvr := (NNReal.coe_le_coe.mpr hv).trans_lt ht
    obtain ⟨hj,hjl,hw⟩ := white_terminal h hc hi₀ v (f.flow (r-v)).f (f.flow (r-v)).int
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
    filter_upwards [he v hv,root_charge_white h f r v] with ω hw hc
    rw [tilt,Probe.test,← Real.exp_add,hw,← hc,walshValue,WalshExp.logValue]
    congr 1
    ring
  exact (integral_congr_ae (ae_restrict_of_ae (hy t le_rfl))).trans
    ((walsh_mart W hp hl hd hb hst le_rfl hA).trans
      (integral_congr_ae (ae_restrict_of_ae (hy s hst))).symm)

end SHEUnified.Group12.ExcessTilt
end
#check @SHEUnified.Group12.ExcessTilt.root_white_tilt
#print axioms SHEUnified.Group12.ExcessTilt.root_white_tilt
