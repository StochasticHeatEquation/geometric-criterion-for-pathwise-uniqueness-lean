import Unified.Local18.WindowLimit

/-! From true point-test martingales at positive lags to conditional
means for every measurable window at the original terminal time. -/
noncomputable section
open MeasureTheory Set Filter Topology
open Unified.Shift Unified.Shift.Endpoint Unified.HeatStart
open scoped NNReal ENNReal

namespace Unified.Local18
local notation "FM" => FiniteMeasure ℝ

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FM}

def PoleMeans (P : Measure Ω) (F : Filtration ℝ≥0 m) (X : Paths.Process Ω) : Prop :=
  ∀ n : ℕ, ∀ x : ℝ, ∃ M : ℝ≥0 → Ω → ℝ, Martingale M F P ∧
    ∀ t : ℝ≥0, t ≤ 1 → ∀ᵐ ω ∂P, evolve (X t ω) (1+lag n-t) x = M t ω

def reading (A : Set ℝ) (t : ℝ≥0) (η : FM) :=
  if (t:ℝ) < 1 then heatRead A (1-t) η else (η : Measure ℝ).real A

theorem reading_meas {A : Set ℝ} (ha : MeasurableSet A) (t : ℝ≥0) :
    Measurable (reading A t) := by
  unfold reading
  by_cases ht : (t:ℝ) < 1
  · simp only [ite_eq_left ht]
    exact heatRead_meas _ _
  simp only [ite_eq_right ht]
  exact ((Measure.measurable_coe ha).comp measurable_subtypeVal).ennreal_toReal

theorem pole_pos (n : ℕ) {t : ℝ≥0} (ht : t ≤ 1) : 0 < 1 + lag n - t := by
  have h : (t:ℝ) ≤ 1 := by exact_mod_cast ht
  linarith [(lag_mem n).1]

theorem read_expectation {Q : Measure Ω} [IsFiniteMeasure Q] {Y : Ω → FM} (my : Measurable Y)
    {r : ℝ} (hr : 0 < r) (A : Set ℝ) :
    (∫⁻ ω, ENNReal.ofReal (heatRead A r (Y ω)) ∂Q) =
      ∫⁻ x in A, ∫⁻ ω, ENNReal.ofReal (evolve (Y ω) r x) ∂Q := by
  have h : Measurable (fun z : Ω × ℝ => evolve (Y z.1) r z.2) :=
    Absorption.joint_heat.comp ((my.comp measurable_fst).prodMk
      (measurable_const.prodMk measurable_snd))
  rw [← lintegral_lintegral_swap
    (f := fun ω x => ENNReal.ofReal (evolve (Y ω) r x)) h.ennreal_ofReal.aemeasurable]
  exact lintegral_congr fun ω => ofReal_integral_eq_lintegral_ofReal
    (HeatStart.integrable (Y ω) hr).integrableOn (ae_of_all _ (nonneg _ _))

theorem conditional_read (p : PoleMeans P F X) (ad : Adapted F X) {s t : ℝ≥0}
    (hs : s ≤ t) (ht : t ≤ 1) {B : Set Ω} (hb : MeasurableSet[F s] B) (n : ℕ) (A : Set ℝ) :
    (∫⁻ ω in B, ENNReal.ofReal (heatRead A (1+lag n-s) (X s ω)) ∂P) =
      ∫⁻ ω in B, ENNReal.ofReal (heatRead A (1+lag n-t) (X t ω)) ∂P := by
  rw [read_expectation ((ad s).mono (F.le _) le_rfl) (pole_pos n (hs.trans ht)),
    read_expectation ((ad t).mono (F.le _) le_rfl) (pole_pos n ht)]
  apply lintegral_congr
  intro x
  obtain ⟨M,hm,e⟩ := p n x
  have l : (fun ω => evolve (X s ω) (1+lag n-s) x) =ᵐ[P] M s := e s (hs.trans ht)
  have r : (fun ω => evolve (X t ω) (1+lag n-t) x) =ᵐ[P] M t := e t ht
  rw [← ofReal_integral_eq_lintegral_ofReal
      ((hm.integrable s).congr l.symm).integrableOn (ae_of_all _ fun _ => nonneg _ _ _),
    ← ofReal_integral_eq_lintegral_ofReal
      ((hm.integrable t).congr r.symm).integrableOn (ae_of_all _ fun _ => nonneg _ _ _),
    integral_congr_ae (ae_restrict_of_ae l), integral_congr_ae (ae_restrict_of_ae r),
    hm.setIntegral_eq hs hb]

theorem integrable_total (p : PoleMeans P F X) (ad : Adapted F X)
    (init : ∀ᵐ ω ∂P, X 0 ω = μ) {t : ℝ≥0} (ht : t ≤ 1) :
    Integrable (fun ω => (X t ω : Measure ℝ).real univ) P := by
  have eq := conditional_read p ad (show (0:ℝ≥0) ≤ t from bot_le) ht MeasurableSet.univ 0 univ
  have z := pole_pos 0 (show (0:ℝ≥0) ≤ 1 from bot_le)
  simp only [heatRead,setIntegral_univ,setLIntegral_univ,HeatStart.mass _ z,
    HeatStart.mass _ (pole_pos 0 ht)] at eq
  have mm : Measurable (fun ω => (X t ω : Measure ℝ).real univ) :=
    ((Measure.measurable_coe MeasurableSet.univ).comp
      (measurable_subtypeVal.comp ((ad t).mono (F.le _) le_rfl))).ennreal_toReal
  refine ⟨mm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal
    (ae_of_all _ fun _ => measureReal_nonneg)).mpr ?_⟩
  rw [← eq]
  refine lt_of_eq_of_lt (lintegral_congr_ae
    (g := fun _ => ENNReal.ofReal ((μ : Measure ℝ).real univ)) ?_) (by simp)
  exact init.mono fun ω hw => congrArg (fun η : FM => ENNReal.ofReal ((η : Measure ℝ).real univ)) hw

theorem reading_limit {A : Set ℝ} (ha : MeasurableSet A) {t : ℝ≥0} (ht : t ≤ 1)
    (η : FM) (reg : t = 1 → η ∈ regularMeasures) :
    Tendsto (fun n => heatRead A (1+lag n-t) η) atTop (𝓝 (reading A t η)) := by
  rcases ht.eq_or_lt with rfl | lt
  · simp only [NNReal.coe_one, add_sub_cancel_left, reading, lt_self_iff_false, ite_false]
    exact terminal_heatRead ha (reg rfl)
  have h : (t:ℝ) < 1 := by exact_mod_cast lt
  simp only [reading, ite_eq_left h, show ∀ a : ℝ, 1+a-t = 1-t+a by intro a; ring]
  exact positive_heatRead ha (sub_pos.mpr h) η

theorem read_tendsto (p : PoleMeans P F X) (ad : Adapted F X)
    (init : ∀ᵐ ω ∂P, X 0 ω = μ) (fixed : Fixed X P)
    {A : Set ℝ} (ha : MeasurableSet A) {t : ℝ≥0} (ht : t ≤ 1) (B : Set Ω) :
    Tendsto (fun n => ∫ ω in B, heatRead A (1+lag n-t) (X t ω) ∂P)
      atTop (𝓝 (∫ ω in B, reading A t (X t ω) ∂P)) := by
  have tot := integrable_total p ad init ht
  refine tendsto_integral_of_dominated_convergence (fun ω => (X t ω : Measure ℝ).real univ)
    (fun n => ((heatRead_meas _ _).comp ((ad t).mono (F.le _) le_rfl)).aestronglyMeasurable)
    tot.integrableOn ?_ ?_
  · intro n
    refine ae_of_all _ fun ω => ?_
    have h := heatRead_bound A (pole_pos n ht) (X t ω)
    exact (Real.norm_of_nonneg h.1).le.trans h.2
  obtain ⟨v,_,hv⟩ := fixed 1 zero_lt_one
  filter_upwards [ae_restrict_of_ae hv] with ω hw
  apply reading_limit ha ht
  rintro rfl
  exact ⟨v ω, hw.1, hw.2⟩

end Unified.Local18
