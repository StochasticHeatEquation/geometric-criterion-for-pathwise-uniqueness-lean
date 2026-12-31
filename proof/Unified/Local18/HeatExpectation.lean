import Unified.Local18.Poles17
import Unified.Local18.WindowMean

/-! Heat readings at an arbitrary positive deterministic horizon. The
equality uses the true projection, including the initial time. -/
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


theorem projection_average (q : heatProjection P F X) (init : ∀ᵐ ω ∂P, X 0 ω = μ)
    (ht : 0 < T) (hr : 0 < r) (x : ℝ) :
    Integrable (fun ω => evolve (X T ω) r x) P ∧
      (∫ ω, evolve (X T ω) r x ∂P) = evolve μ (T+r) x := by
  have e := q 0 T r x le_rfl (NNReal.coe_pos.mpr ht) hr
  simp only [zero_add,Real.toNNReal_zero,Real.toNNReal_coe] at e
  refine ⟨e.1,?_⟩
  rw [← integral_condExp (F.le 0),integral_congr_ae e.2]
  exact (integral_congr_ae (init.mono fun ω hw =>
    congrArg (fun η : FM => evolve η (T+r) x) hw)).trans (by simp)

theorem heat_average (q : heatProjection P F X) (ad : Adapted F X)
    (init : ∀ᵐ ω ∂P, X 0 ω = μ) (ht : 0 < T) (hr : 0 < r) (A : Set ℝ) :
    (∫⁻ ω, ENNReal.ofReal (heatRead A r (X T ω)) ∂P) =
      ENNReal.ofReal (heatRead A (T+r) μ) := by
  rw [read_expectation ((ad T).mono (F.le _) le_rfl) hr,
    show heatRead A (T+r) μ = ∫ x in A, evolve μ (T+r) x from rfl,
    ofReal_integral_eq_lintegral_ofReal
      (HeatStart.integrable μ (add_pos (NNReal.coe_pos.mpr ht) hr)).integrableOn
      (ae_of_all _ (nonneg _ _))]
  apply lintegral_congr
  intro x
  obtain ⟨hi,e⟩ := projection_average q init ht hr x
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => nonneg ..),e]

theorem mass_integrable_at (q : heatProjection P F X) (ad : Adapted F X)
    (init : ∀ᵐ ω ∂P, X 0 ω = μ) (ht : 0 < T) :
    Integrable (fun ω => (X T ω : Measure ℝ).real univ) P := by
  have e := heat_average q ad init ht zero_lt_one univ
  simp only [heatRead,setIntegral_univ,HeatStart.mass _ zero_lt_one,
    HeatStart.mass _ (add_pos (NNReal.coe_pos.mpr ht) zero_lt_one)] at e
  have mm : Measurable (fun ω => (X T ω : Measure ℝ).real univ) :=
    ((Measure.measurable_coe MeasurableSet.univ).comp
      (measurable_subtypeVal.comp ((ad T).mono (F.le _) le_rfl))).ennreal_toReal
  exact ⟨mm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal
    (ae_of_all _ fun _ => measureReal_nonneg)).mpr (e.trans_lt ENNReal.ofReal_lt_top)⟩

theorem set_average (q : heatProjection P F X) (ad : Adapted F X)
    (init : ∀ᵐ ω ∂P, X 0 ω = μ) (fix : Fixed X P) (ht : 0 < T) (ha : MeasurableSet A) :
    (∫ ω, (X T ω : Measure ℝ).real A ∂P) = heatRead A T μ := by
  have hm := mass_integrable_at q ad init ht
  have hp (n : ℕ) := (lag_mem n).1
  have bound (n : ℕ) (ω : Ω) :
      ‖heatRead A (lag n) (X T ω)‖ ≤ (X T ω : Measure ℝ).real univ := by
    obtain ⟨b,c⟩ := heatRead_bound A (hp n) (X T ω)
    exact (Real.norm_of_nonneg b).le.trans c
  have me (n : ℕ) := ((heatRead_meas A (lag n)).comp
    ((ad T).mono (F.le _) le_rfl)).aestronglyMeasurable (μ := P)
  have e (n : ℕ) : (∫ ω, heatRead A (lag n) (X T ω) ∂P) = heatRead A (T+lag n) μ := by
    have hi : Integrable (fun ω => heatRead A (lag n) (X T ω)) P := hm.mono' (me n) (ae_of_all _ (bound n))
    have he := heat_average q ad init ht (hp n) A
    rw [← ofReal_integral_eq_lintegral_ofReal hi
      (ae_of_all _ fun _ => (heatRead_bound A (hp n) _).1)] at he
    exact (ENNReal.ofReal_eq_ofReal_iff
      (integral_nonneg fun _ => (heatRead_bound A (hp n) _).1)
      (heatRead_bound A (add_pos (NNReal.coe_pos.mpr ht) (hp n)) μ).1).mp he
  refine tendsto_nhds_unique
    (tendsto_integral_of_dominated_convergence _ me hm (fun n => ae_of_all _ (bound n)) ?_)
    ((positive_heatRead ha (NNReal.coe_pos.mpr ht) μ).congr' (Eventually.of_forall fun n => (e n).symm))
  obtain ⟨v,_,hv⟩ := fix T ht
  filter_upwards [hv] with ω hw
  exact terminal_heatRead ha (η := X T ω) ⟨v ω,hw.1,hw.2⟩

end Unified.Local18
