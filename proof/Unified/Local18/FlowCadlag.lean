import Unified.Local18.FlowWindow
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.DiracProba

/-! Pairing a bounded jointly continuous probe with a weakly càdlàg
finite measure path. The zero-measure case uses only convergence of
mass. No density or pathwise total-mass cap is needed. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open Unified.Shift Unified.Shift.Endpoint Unified.HeatStart Unified.Resolve
open scoped NNReal ENNReal BoundedContinuousFunction

namespace Unified.Local18
local notation "FM" => FiniteMeasure ℝ
universe v

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FM} {u : Paths.Field Ω}

theorem product_read (g : (ℝ × ℝ) →ᵇ ℝ) (t : ℝ) (ν : FM) :
    (ν.mass:ℝ) * (∫ z, g z ∂((diracProba t).prod ν.normalize : Measure (ℝ × ℝ))) =
      ∫ y, g (t,y) ∂(ν : Measure ℝ) := by
  have hi : Integrable g ((Measure.dirac t).prod (ν.normalize : Measure ℝ)) :=
    (integrable_const ‖g‖).mono' g.continuous.aestronglyMeasurable
      (ae_of_all _ fun z => g.norm_coe_le_norm z)
  change (ν.mass:ℝ) * (∫ z, g z ∂(Measure.dirac t).prod (ν.normalize : Measure ℝ)) = _
  rw [integral_prod _ hi,integral_dirac]
  conv_rhs => rw [ν.self_eq_mass_smul_normalize,FiniteMeasure.toMeasure_smul,
    integral_smul_nnreal_measure]
  rfl

theorem continuous_read (g : (ℝ × ℝ) →ᵇ ℝ) :
    Continuous (fun p : ℝ × FM => ∫ y, g (p.1,y) ∂(p.2 : Measure ℝ)) := by
  refine continuous_iff_continuousAt.mpr ?_
  rintro ⟨t,ν⟩
  have hm := (NNReal.continuous_coe.comp (FiniteMeasure.continuous_mass.comp
    (show Continuous (Prod.snd : ℝ × FM → FM) from continuous_snd))).tendsto (t,ν)
  by_cases h : ν = 0
  · subst ν
    change Tendsto _ _ (𝓝 (∫ y, g (t,y) ∂((0:FM) : Measure ℝ)))
    simp only [FiniteMeasure.toMeasure_zero,integral_zero_measure]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hlim := hm.const_mul ‖g‖
    simp only [Function.comp_apply,FiniteMeasure.zero_mass,NNReal.coe_zero,mul_zero] at hlim
    exact squeeze_zero (fun _ => norm_nonneg _)
      (fun p => Clock.pairing_bound (fun y => g.norm_coe_le_norm (p.1,y)) p.2) hlim
  have hx : Tendsto (fun p : ℝ × FM => p.2.normalize) (𝓝 (t,ν)) (𝓝 ν.normalize) :=
    FiniteMeasure.tendsto_normalize_of_tendsto (continuous_snd.tendsto (t,ν)) h
  have hd := (continuous_diracProba.comp continuous_fst).tendsto (t,ν)
  have he := (ProbabilityMeasure.continuous_prod.tendsto _).comp (hd.prodMk_nhds hx)
  have hw := hm.mul (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp he g)
  simpa only [ContinuousAt,Function.comp_def,product_read] using hw

theorem flow_continuous (f : Probe) :
    Continuous (fun p : ℝ × FM => (f.flow p.1).test p.2) := by
  let g : (ℝ × ℝ) →ᵇ ℝ := .ofNormedAddCommGroup _ f.flow_cont ‖f.f‖
    (fun p => Mild.heat_bound f.f ((Real.sqrt p.1)^2) p.2)
  exact (continuous_read g).neg.rexp

theorem flow_cadlag (f : Probe) (r : ℝ) {Y : ℝ≥0 → FM} (hy : IsCadlag Y) :
    IsCadlag (fun t : ℝ≥0 => (f.flow (r-t)).test (Y t)) :=
  ((continuous_const (y := r)).sub NNReal.continuous_coe).isCadlag.continuous_comp₂
    (φ := fun t η => (f.flow t).test η) hy (flow_continuous f)

end Unified.Local18
