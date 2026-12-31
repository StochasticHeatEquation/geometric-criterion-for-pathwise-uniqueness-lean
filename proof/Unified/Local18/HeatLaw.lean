import Unified.Local18.HeatExpectation
import Unified.Local18.SolutionZero

/-! The mean measure on all Borel sets. No absolute continuity of the
initial state is needed. The zero branch uses absorption. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open Unified.Shift Unified.Shift.Endpoint Unified.HeatStart Unified.Local18.Reuse17.Physical
open scoped NNReal ENNReal BoundedContinuousFunction

namespace Unified.Local18
local notation "FM" => FiniteMeasure ℝ
universe v

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FM} {u : Paths.Field Ω}

variable {T : ℝ≥0} {r : ℝ} {A : Set ℝ}



def HeatLaw (P : Measure Ω) (μ : FM) (X : Paths.Process Ω) : Prop :=
  ∀ T : ℝ≥0, 0 < T → Measurable (X T) ∧
    P.bind (fun ω => (X T ω : Measure ℝ)) =
      volume.withDensity (fun z => ENNReal.ofReal (evolve μ T z))

theorem law_of_projection (q : heatProjection P F X) (ad : Adapted F X)
    (init : ∀ᵐ ω ∂P, X 0 ω = μ) (fix : Fixed X P) : HeatLaw P μ X := by
  intro T ht
  have my := (ad T).mono (F.le _) le_rfl
  have mx : Measurable (fun ω => (X T ω : Measure ℝ)) := measurable_subtypeVal.comp my
  refine ⟨my,?_⟩
  ext A ha
  have i : Integrable (fun ω => (X T ω : Measure ℝ).real A) P := by
    refine (mass_integrable_at q ad init ht).mono'
      ((Measure.measurable_coe ha).comp mx).ennreal_toReal.aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact measureReal_mono (subset_univ _)
  rw [Measure.bind_apply ha mx.aemeasurable,withDensity_apply _ ha,
    ← ofReal_integral_eq_lintegral_ofReal
      (HeatStart.integrable μ (NNReal.coe_pos.mpr ht)).integrableOn (ae_of_all _ (nonneg _ _)),
    ← show _ = ∫ z in A, evolve μ T z from set_average q ad init fix ht ha,
    ofReal_integral_eq_lintegral_ofReal i (ae_of_all _ fun _ => measureReal_nonneg)]
  exact lintegral_congr fun ω => (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm

omit [IsProbabilityMeasure P] in
theorem zero_heat_law (ad : Adapted F X) (zero : ∀ᵐ ω ∂P, ∀ t, X t ω = 0) :
    HeatLaw P 0 X := by
  intro T _
  have my := (ad T).mono (F.le _) le_rfl
  have mx : Measurable (fun ω => (X T ω : Measure ℝ)) := measurable_subtypeVal.comp my
  refine ⟨my,?_⟩
  ext A ha
  rw [Measure.bind_apply ha mx.aemeasurable,withDensity_apply _ ha]
  trans ∫⁻ _ω, (0:ℝ≥0∞) ∂P
  · apply lintegral_congr_ae
    filter_upwards [zero] with ω hw
    simp [hw T]
  · simp [evolve]

variable [F.IsRightContinuous] [F.IsComplete P] {γ : ℝ}
    {W : WhiteNoise P F} {a : Stable.Index} {N : Stable.MarkedPRM a P F}

theorem white_heat_law (h : Gaussian.Solution W γ μ X u) : HeatLaw P μ X :=
  law_of_projection (white_projection h) h.paths.adapted h.paths.initial h.paths.fixed

theorem jump_heat_law (h : Stable.LocalSolution N γ μ X u) : HeatLaw P μ X :=
  law_of_projection (jump_projection h) h.paths.adapted h.paths.initial h.paths.fixed

theorem white_start_heat_law (h : WhiteStart W γ (fun _ => μ) X u) : HeatLaw P μ X := by
  by_cases hz : μ = 0
  · subst μ
    exact zero_heat_law h.1.paths.adapted ((white_zero_start h).mono fun _ hw => hw rfl)
  exact white_heat_law (white_start_iff.mpr ⟨hz,h⟩)

theorem jump_start_heat_law (h : JumpStart N γ (fun _ => μ) X u) : HeatLaw P μ X := by
  by_cases hz : μ = 0
  · subst μ
    exact zero_heat_law h.1.paths.adapted ((jump_zero_start h).mono fun _ hw => hw rfl)
  exact jump_heat_law (jump_start_iff.mpr ⟨hz,h⟩)

end Unified.Local18
