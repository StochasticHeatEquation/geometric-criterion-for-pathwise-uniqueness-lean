import Unified.ClockStop
import SheTheorem.EnergyLocalization
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory09

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} {u : Paths.Field Ω} {σ : Ω → WithTop ℝ≥0} {j : ℝ}

/-- Sample and strictly positive time, including the stopping endpoint. -/
def stopped (P : Measure Ω) (σ : Ω → WithTop ℝ≥0) : Measure (Ω × ℝ) :=
  (P.prod (volume.restrict (Ioi (0:ℝ)))).restrict
    {p | (p.2.toNNReal : WithTop ℝ≥0) ≤ σ p.1}

instance [SFinite P] : SFinite (stopped P σ) := by unfold stopped; infer_instance

def leftField (u : Paths.Field Ω) (p : Ω × ℝ) (y : ℝ) : ℝ := u p.2.toNNReal p.1 y

def rate (u : Paths.Field Ω) (j : ℝ) (p : (Ω × ℝ) × ℝ) : ℝ := leftField u p.1 p.2 ^ j

def rootRate (u : Paths.Field Ω) (j : ℝ) (t : ℝ≥0) (ω : Ω) (y : ℝ) : ℝ :=
  (u t ω y : ℝ) ^ (j/2)

theorem measurable_leftField (hu : Paths.PredictableField F.predictable u) :
    Measurable (Function.uncurry (leftField u)) := by
  have hm : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => u p.1.1 p.1.2 p.2) :=
    Measurable.mono hu (MeasurableSpace.prod_mono (predictable_le_ambient F) le_rfl) le_rfl
  exact NNReal.continuous_coe.measurable.comp (hm.comp
    (((measurable_real_toNNReal.comp measurable_fst.snd).prodMk measurable_fst.fst).prodMk
      measurable_snd))

theorem pred_rootRate (hu : Paths.PredictableField F.predictable u) (j : ℝ) :
    PredictableField F (rootRate u j) :=
  (NNReal.continuous_coe.measurable.comp hu).pow_const _

theorem pathEnergy_power (hu : Paths.PredictableField F.predictable u) (hj : 0 ≤ j)
    (t : ℝ≥0) (ω : Ω) :
    pathEnergy (rootRate u j) t ω =
      ∫⁻ p, Clock.power u j ω p ∂Clock.spaceTime t := by
  rw [Clock.spaceTime,lintegral_prod _ (Clock.measurable_power hu _ ω).aemeasurable]
  apply lintegral_congr
  intro s
  apply lintegral_congr
  intro y
  simp only [rootRate, Clock.power, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (NNReal.coe_nonneg _) j),
    ← Real.rpow_two, ← Real.rpow_mul (NNReal.coe_nonneg _), div_mul_cancel₀ j (two_ne_zero),
    ← ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg _) hj, ENNReal.ofReal_coe_nnreal]

theorem cut_measurable (hσ : IsStoppingTime F σ) :
    MeasurableSet {p : Ω × ℝ | (p.2.toNNReal : WithTop ℝ≥0) ≤ σ p.1} :=
  measurableSet_le (WithTop.measurable_coe.comp (measurable_real_toNNReal.comp measurable_snd))
    ((hσ.measurable.mono hσ.measurableSpace_le le_rfl).comp measurable_fst)

omit m in
theorem rate_nonneg (u : Paths.Field Ω) (j : ℝ) (p : (Ω × ℝ) × ℝ) : 0 ≤ rate u j p :=
  Real.rpow_nonneg (NNReal.coe_nonneg _) _

/-- Tonelli in the product order used for the left density. -/
theorem stopped_rate_bound [IsProbabilityMeasure P]
    (hu : Paths.PredictableField F.predictable u) (hσ : IsStoppingTime F σ)
    {n : ℕ} (hle : σ ≤ energyStop (rootRate u j) n) :
    (∫⁻ p, ‖rate u j p‖ₑ ∂(stopped P σ).prod volume) ≤ n := by
  have hm : Measurable (fun p => ‖rate u j p‖ₑ) :=
    ((measurable_leftField hu).pow_const j).eNorm
  have hg := hm.lintegral_prod_right' (ν := volume)
  rw [lintegral_prod _ hm.aemeasurable,stopped,← lintegral_indicator (cut_measurable hσ),
    lintegral_prod _ (hg.indicator (cut_measurable hσ)).aemeasurable]
  refine le_trans (lintegral_mono (g := fun _ => (n : ℝ≥0∞)) ?_) (by simp)
  intro ω
  refine le_trans ?_ (stopped_pathEnergy_le (rootRate u j) n ω)
  refine le_trans (lintegral_mono_ae ?_) (setLIntegral_le_lintegral (Ioi (0:ℝ)) _)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  change 0 < s at hs
  by_cases h : (s.toNNReal : WithTop ℝ≥0) ≤ σ ω
  · rw [indicator_of_mem (show (ω,s) ∈ {p : Ω × ℝ | (p.2.toNNReal : WithTop ℝ≥0) ≤ σ p.1} from h)]
    apply lintegral_mono
    intro y
    simp only [zeroExtendField, ite_eq_left hs.le, stopField, ite_eq_left
      (And.intro (Real.toNNReal_pos.mpr hs) (h.trans (hle ω))), rootRate, rate, leftField,
      ← Real.rpow_two, ← Real.rpow_mul (NNReal.coe_nonneg _), div_mul_cancel₀ j (two_ne_zero),
      le_refl]
  · rw [indicator_of_notMem (show (ω,s) ∉ {p : Ω × ℝ | (p.2.toNNReal : WithTop ℝ≥0) ≤ σ p.1} from h)]
    exact bot_le

theorem stopped_rate_integrable [IsProbabilityMeasure P]
    (hu : Paths.PredictableField F.predictable u) (hσ : IsStoppingTime F σ)
    {n : ℕ} (hle : σ ≤ energyStop (rootRate u j) n) :
    Integrable (rate u j) ((stopped P σ).prod volume) :=
  ⟨((measurable_leftField hu).pow_const j).aestronglyMeasurable,
    hasFiniteIntegral_iff_eNorm.mpr ((stopped_rate_bound hu hσ hle).trans_lt
      (ENNReal.natCast_lt_top n))⟩

theorem stopped_square [IsProbabilityMeasure P]
    (hu : Paths.PredictableField F.predictable u) (hσ : IsStoppingTime F σ)
    {n : ℕ} (hle : σ ≤ energyStop (rootRate u 2) n) :
    (∀ᵐ p ∂stopped P σ, MemLp (leftField u p) 2 volume) ∧
    Integrable (fun p => ∫ y, leftField u p y ^ 2) (stopped P σ) := by
  have hi : Integrable (fun p : (Ω × ℝ) × ℝ => leftField u p.1 p.2 ^ 2)
      ((stopped P σ).prod volume) := by
    have h := stopped_rate_integrable (P := P) hu hσ hle
    unfold rate at h
    simpa only [Real.rpow_two] using h
  refine ⟨?_,hi.integral_prod_left⟩
  filter_upwards [hi.prod_right_ae] with p hp
  exact (memLp_two_iff_integrable_sq ((measurable_leftField hu).comp
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr hp

end Unified.Theory09
