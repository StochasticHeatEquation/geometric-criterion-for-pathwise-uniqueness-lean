import Unified.Local18.WindowMean

/-! Transfer the set-integral identities through the fixed cut and
restrict to an event of the restart past. No conditioning on a future exit. -/
noncomputable section
open MeasureTheory Set Filter Topology
open Unified.Shift Unified.Shift.Endpoint Unified.HeatStart
open scoped NNReal ENNReal

namespace Unified.Local18
local notation "FM" => FiniteMeasure ℝ

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FM}

theorem reading_integrable (p : PoleMeans P F X) (ad : Adapted F X)
    (init : ∀ᵐ ω ∂P, X 0 ω = μ) {A : Set ℝ} (ha : MeasurableSet A)
    {t : ℝ≥0} (ht : t ≤ 1) : Integrable (fun ω => reading A t (X t ω)) P := by
  refine (integrable_total p ad init ht).mono'
    ((reading_meas ha t).comp ((ad t).mono (F.le _) le_rfl)).aestronglyMeasurable ?_
  filter_upwards with ω
  unfold reading
  split_ifs with h
  · have b := heatRead_bound A (sub_pos.mpr h) (X t ω)
    exact (Real.norm_of_nonneg b.1).le.trans b.2
  rw [Real.norm_of_nonneg measureReal_nonneg]
  exact measureReal_mono (subset_univ A)

theorem reading_conditional (p : PoleMeans P F X) (ad : Adapted F X)
    (init : ∀ᵐ ω ∂P, X 0 ω = μ) (fixed : Fixed X P) {A : Set ℝ} (ha : MeasurableSet A)
    {s t : ℝ≥0} (hs : s ≤ t) (ht : t ≤ 1) {B : Set Ω} (hb : MeasurableSet[F s] B) :
    (∫ ω in B, reading A s (X s ω) ∂P) = ∫ ω in B, reading A t (X t ω) ∂P := by
  have l := read_tendsto p ad init fixed ha (hs.trans ht) B
  have r := read_tendsto p ad init fixed ha ht B
  refine tendsto_nhds_unique l (r.congr' (Eventually.of_forall ?_))
  intro n
  have e := conditional_read p ad hs ht hb n A
  exact (integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun ω => (heatRead_bound A (pole_pos n ht) (X t ω)).1)
    ((heatRead_meas A _).comp ((ad t).mono (F.le _) le_rfl)).aestronglyMeasurable).trans
    ((congrArg ENNReal.toReal e.symm).trans (integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun ω => (heatRead_bound A (pole_pos n (hs.trans ht)) (X s ω)).1)
      ((heatRead_meas A _).comp ((ad s).mono (F.le _) le_rfl)).aestronglyMeasurable).symm)

def stepIndex (n : ℕ) (s : ℝ≥0) : ℝ≥0 := min (1-stepTime n+s).toNNReal 1

theorem index_mono (n : ℕ) : Monotone (stepIndex n) :=
  fun _ _ h => min_le_min (Real.toNNReal_mono (add_le_add le_rfl (NNReal.coe_le_coe.mpr h))) le_rfl

theorem index_le (n : ℕ) (s : ℝ≥0) : stepIndex n s ≤ 1 := min_le_right _ _

theorem stepTime_le (n : ℕ) : stepTime n ≤ 1 :=
  pow_le_one₀ (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num)

def stepFiltration (F : Filtration ℝ≥0 m) (n : ℕ) : Filtration ℝ≥0 m :=
  ⟨fun s => F (stepIndex n s), fun _ _ h => F.mono (index_mono n h), fun _ => F.le _⟩

omit m in
theorem backward_read (X : Paths.Process Ω) (a b R : ℝ) (n : ℕ) (s : ℝ≥0) :
    backwardWindow X a b R n s =
      fun ω => reading (heatWindow a b R n) (stepIndex n s) (X (stepIndex n s) ω) := by
  funext ω
  have e : ((1-stepTime n+s).toNNReal : ℝ) = 1-stepTime n+s :=
    Real.coe_toNNReal _ (add_nonneg (sub_nonneg.mpr (stepTime_le n)) s.coe_nonneg)
  by_cases h : (s:ℝ) < stepTime n
  · have l : (1-stepTime n+s).toNNReal < 1 := by
      rw [← NNReal.coe_lt_coe,e,NNReal.coe_one]
      linarith
    rw [backwardWindow,ite_eq_left h,reading,stepIndex,min_eq_left l.le,e,
      ite_eq_left (by linarith : 1-stepTime n+s < 1),
      show 1-(1-stepTime n+s) = stepTime n-s by ring,heatRead_pair _ (sub_pos.mpr h)]
  have l : 1 ≤ (1-stepTime n+s).toNNReal := by
    rw [← NNReal.coe_le_coe,e,NNReal.coe_one]
    linarith
  rw [backwardWindow,ite_eq_right h,reading,stepIndex,min_eq_right l,NNReal.coe_one,
    ite_eq_right (lt_irrefl _)]

theorem window_martingale (p : PoleMeans P F X) (ad : Adapted F X)
    (init : ∀ᵐ ω ∂P, X 0 ω = μ) (fixed : Fixed X P)
    (a b R : ℝ) (n : ℕ) {E : Set Ω} (me : MeasurableSet[F (stepIndex n 0)] E) :
    Martingale (backwardWindow X a b R n) (stepFiltration F n) (P.restrict E) := by
  have ha : MeasurableSet (heatWindow a b R n) := measurableSet_Ioo
  have sm (s) : StronglyMeasurable[F (stepIndex n s)] (backwardWindow X a b R n s) := by
    rw [backward_read]
    exact ((reading_meas ha _).comp (ad _)).stronglyMeasurable
  have hi (s) : Integrable (backwardWindow X a b R n s) (P.restrict E) := by
    rw [backward_read]
    exact (reading_integrable p ad init ha (index_le n s)).integrableOn
  refine ⟨sm,fun {s t} h => ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (F.le (stepIndex n s)) (hi t)
    (fun _ _ _ => (hi s).integrableOn) ?_ (sm s).aestronglyMeasurable).symm
  intro B hb _
  have ma := F.mono (index_mono n (show 0 ≤ s from bot_le)) E me
  rw [Measure.restrict_restrict (F.le _ _ hb),backward_read,backward_read]
  exact reading_conditional p ad init fixed ha (index_mono n h) (index_le n t) (hb.inter ma)

end Unified.Local18
