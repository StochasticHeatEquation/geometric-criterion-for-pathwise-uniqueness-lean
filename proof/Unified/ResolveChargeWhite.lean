import Unified.ResolveCharge

open MeasureTheory Set Filter Real SheTheorem
open scoped Topology ENNReal NNReal BoundedContinuousFunction
noncomputable section
namespace Unified.Resolve
open Shift Gaussian
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {W : WhiteNoise P F} {γ : ℝ} {u : Paths.Field Ω}
    {ξ : Ω → FiniteMeasure ℝ} {X : Paths.Process Ω}

private theorem flow_aux (φ : ℝ × ℝ → ℝ) (r B : ℝ)
    (hm : Continuous φ) (hb : ∀ p, ‖φ p‖ ≤ B) :
    Mild.Good (fun p => φ (r-(p.1:ℝ),p.2)) :=
  ⟨hm.measurable.comp (show Measurable (fun p : ℝ≥0 × ℝ => (r-(p.1:ℝ),p.2)) by fun_prop),
    B,fun p => hb _⟩

theorem Probe.flow_good (f : Probe) (r : ℝ) :
    Mild.Good (fun p => (f.flow (r-p.1)).f p.2) :=
  flow_aux _ r ‖f.f‖ f.flow_cont (fun p => Mild.heat_bound f.f ((Real.sqrt p.1)^2) p.2)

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

private theorem charge_aux (h : WhiteStart W γ ξ X u) (φ : Mild.Test) (hφ : Mild.Good φ) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, (pathEnergy (integrand γ u φ) t ω).toReal =
      ∫ s in Ioc (0:ℝ) (t:ℝ), ∫ x, φ (s.toNNReal,x) ^ (2:ℝ) * (u s.toNNReal ω x : ℝ)^(2*γ) := by
  have w : WhiteInput W γ u := ⟨h.1.paths.predictable,le_trans (by norm_num) h.1.admissible.1,
    fun s => h.1.global_clock.mono fun _ hk => hk s⟩
  filter_upwards [w.testLocal hφ t] with ω hw
  rw [energy_eq (predictable_integrand h.1.paths.predictable γ hφ.1) ω t hw]
  apply integral_congr_ae
  filter_upwards with s
  apply integral_congr_ae
  filter_upwards with x
  simp only [integrand,mul_pow,rpow_two,mul_comm (2:ℝ) γ,
    rpow_mul (NNReal.coe_nonneg _)]

theorem charge_white (h : WhiteStart W γ ξ X u) (f : Probe) (r : ℝ) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, (pathEnergy (integrand γ u (fun p => (f.flow (r-p.1)).f p.2)) t ω).toReal =
      charge u 2 (2*γ) f r t ω :=
  charge_aux h _ (f.flow_good r) t
end Unified.Resolve
