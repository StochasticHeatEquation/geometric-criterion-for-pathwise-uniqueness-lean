import Actual.Density
import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure

open MeasureTheory Set Filter SheTheorem Unified Unified.Mild SHEClosed.Joint
  SHEClosed.Conditional SHEClosed.Weighted
open scoped ENNReal NNReal Topology
noncomputable section
namespace SHEClosed.Actual

/-- Mass of the absolute signed measure, with no factor one half. -/
def variation (μ ν : FiniteMeasure ℝ) (t : ℝ) : ℝ≥0∞ :=
  (ν.toMeasure.toSignedMeasure - volume.withDensityᵥ (HeatStart.evolve μ t)).totalVariation univ

theorem variation_eq (μ ν : FiniteMeasure ℝ) {w : ℝ → ℝ≥0} (hm : Measurable w)
    (hw : Integrable fun x => (w x : ℝ)) (hd : ν.toMeasure = Paths.densityMeasure w)
    {t : ℝ} (ht : 0 < t) :
    variation μ ν t = ∫⁻ x, ‖(w x : ℝ) - HeatStart.evolve μ t x‖ₑ := by
  have hf := hw.hasFiniteIntegral
  simp only [HasFiniteIntegral,Real.eNorm_of_nonneg (NNReal.coe_nonneg _),
    ENNReal.ofReal_coe_nnreal] at hf
  have he : ν.toMeasure.toSignedMeasure = volume.withDensityᵥ fun x => (w x : ℝ) := by
    have h' := withDensityᵥ_toReal hm.coe_nnreal_ennreal.aemeasurable hf.ne
    simp only [ENNReal.coe_toReal] at h'
    rw [h']
    congr
  rw [variation,he,← withDensityᵥ_sub hw (HeatStart.integrable μ ht),
    SignedMeasure.totalVariation_eq_variation,Measure.variation_withDensityᵥ
      (hw.sub (HeatStart.integrable μ ht)),withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
  rfl

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    {T : ℝ≥0} {k γ : ℝ} {qs : Set ℝ} {C : ℝ → ℝ}

def error (P : Measure Ω) (X : Paths.Process Ω) (μ : FiniteMeasure ℝ)
    (ht : 0 < T) (x : ℝ) :=
  ∫⁻ ω, ‖(profile X ht x ω : ℝ) - HeatStart.evolve μ T x‖ₑ ∂P

theorem variation_mean (ha : Adapted F X) (ht : 0 < T)
    (h : ∀ x, TerminalResult P X μ ht x k γ qs C)
    (hd : ∀ᵐ ω ∂P, (X T ω : Measure ℝ) = Paths.densityMeasure (fun x => profile X ht x ω)) :
    (∫⁻ ω, variation μ (X T ω) T ∂P) = ∫⁻ x, error P X μ ht x := by
  have hu : Measurable (Function.uncurry (profile X ht)) :=
    (profile_measurable ha ht).mono (MeasurableSpace.prod_mono le_rfl (F.le _)) le_rfl
  have hhm : Measurable (HeatStart.evolve μ T) := (show Continuous (HeatStart.evolve μ T) from
    continuous_iff_continuousAt.mpr fun x =>
      (HeatStart.joint_continuous μ ht x).comp (f:=fun y => ((T:ℝ),y))
        (continuous_const.prodMk continuous_id).continuousAt).measurable
  have hm : Measurable (Function.uncurry (fun x ω =>
      ‖(profile X ht x ω : ℝ) - HeatStart.evolve μ T x‖ₑ)) :=
    ((NNReal.continuous_coe.measurable.comp hu).sub (hhm.comp measurable_fst)).eNorm
  unfold error
  rw [lintegral_lintegral_swap hm.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [hd,profile_aemass ha ht h] with ω hw hi
  have hmp := hu.comp (measurable_prodMk_right (α:=ℝ) (y:=ω))
  simp only [Function.comp_def,Function.uncurry] at hmp
  exact variation_eq μ _ hmp hi hw (NNReal.coe_pos.mpr ht)

theorem error_bounds (ht : 0 < T) {x : ℝ} (h : TerminalResult P X μ ht x k γ qs C) (hq : 1 ∈ qs) :
    error P X μ ht x ≤ ENNReal.ofReal (C 1 *
      ((T:ℝ)^k + (T:ℝ)^(k*(1-γ))*HeatStart.evolve μ T x^γ)) ∧
    error P X μ ht x ≤ ENNReal.ofReal (2 * HeatStart.evolve μ T x) := by
  have hx := h.moment 1 hq
  have hme : AEStronglyMeasurable (fun ω => (profile X ht x ω : ℝ) - HeatStart.evolve μ T x) P :=
    (h.integrable.sub (integrable_const (HeatStart.evolve μ T x))).aestronglyMeasurable
  rw [ENNReal.ofReal_one,eLpNorm_one_eq_lintegral_eNorm hme] at hx
  refine ⟨hx,?_⟩
  unfold error
  apply (lintegral_mono (fun ω => show ‖(profile X ht x ω : ℝ) - HeatStart.evolve μ T x‖ₑ ≤
    ‖(profile X ht x ω : ℝ)‖ₑ + ‖HeatStart.evolve μ T x‖ₑ from eNorm_sub_le)).trans
  rw [lintegral_add_left' h.integrable.aestronglyMeasurable.aemeasurable.eNorm,
    mean_norm h.integrable (fun _ => NNReal.coe_nonneg _) h.mean,lintegral_const,
    Real.eNorm_of_nonneg (HeatStart.nonneg _ _ _),measure_univ,mul_one,two_mul,
    ENNReal.ofReal_add (HeatStart.nonneg _ _ _) (HeatStart.nonneg _ _ _)]

end SHEClosed.Actual
