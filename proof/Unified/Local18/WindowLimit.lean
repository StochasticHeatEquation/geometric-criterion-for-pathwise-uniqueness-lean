import Unified.Local18.ThermalSteps
import Unified.HolderTrace

/-! Pass from the smoothed fixed-time reading to an arbitrary measurable
window. Equal total mass turns the pointwise convergence into convergence
of both the window and its complement. -/
noncomputable section
open MeasureTheory SheTheorem Set Filter Topology
open Unified.HeatStart Unified.Shift Unified.Shift.Endpoint
open scoped NNReal ENNReal

namespace Unified.Local18
local notation "FM" => FiniteMeasure ℝ

theorem set_mass_limit {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ n, Integrable (f n)) (hg : Integrable g)
    (pf : ∀ n x, 0 ≤ f n x) (pg : ∀ x, 0 ≤ g x)
    (eq : ∀ n, (∫ x, f n x) = ∫ x, g x)
    (lim : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    {A : Set ℝ} (ha : MeasurableSet A) :
    Tendsto (fun n => ∫ x in A, f n x) atTop (𝓝 (∫ x in A, g x)) := by
  let u := fun n x => min (f n x) (g x)
  have hu (n) : Integrable (u n) := (hf n).inf hg
  have le (S : Set ℝ) (n : ℕ) : (∫ x in S, u n x) ≤ ∫ x in S, f n x :=
    integral_mono (hu n).integrableOn (hf n).integrableOn (fun _ => min_le_left _ _)
  have low (S : Set ℝ) : Tendsto (fun n => ∫ x in S, u n x) atTop (𝓝 (∫ x in S, g x)) := by
    refine tendsto_integral_of_dominated_convergence g
      (fun n => (hu n).integrableOn.aestronglyMeasurable) hg.integrableOn ?_ ?_
    · exact fun n => ae_of_all _ fun x =>
        (Real.norm_of_nonneg (le_min (pf n x) (pg x))).le.trans (min_le_right _ _)
    exact ae_of_all _ fun x => by simpa [u] using (lim x).min (tendsto_const_nhds (x := g x))
  have high := (tendsto_const_nhds (x := ∫ x, g x)).sub (low Aᶜ)
  rw [← eq_sub_of_add_eq (integral_add_compl ha hg)] at high
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (low A) high (le A) ?_
  intro n
  dsimp only
  linarith only [le Aᶜ n, eq n, integral_add_compl ha (hf n)]

def heatRead (A : Set ℝ) (t : ℝ) (η : FM) := ∫ x in A, evolve η t x

theorem heatRead_bound (A : Set ℝ) {t : ℝ} (ht : 0 < t) (η : FM) :
    0 ≤ heatRead A t η ∧ heatRead A t η ≤ (η : Measure ℝ).real univ :=
  ⟨integral_nonneg (nonneg η t), (setIntegral_le_integral (HeatStart.integrable η ht)
    (ae_of_all _ (nonneg η t))).trans_eq (HeatStart.mass η ht)⟩

theorem heatRead_meas (A : Set ℝ) (t : ℝ) : Measurable (heatRead A t) := by
  have m : Measurable (fun p : FM × ℝ => evolve p.1 t p.2) :=
    Absorption.joint_heat.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  exact (m.stronglyMeasurable.integral_prod_right' (ν := volume.restrict A)).measurable

theorem heatRead_pair (A : Set ℝ) {t : ℝ} (ht : 0 < t) (η : FM) :
    heatRead A t η = ∫ y, windowHeat A t y ∂(η : Measure ℝ) := by
  unfold heatRead evolve windowHeat
  have hi : Integrable (fun p : ℝ × ℝ => heatKernel t (p.1-p.2))
      ((volume.restrict A).prod (η : Measure ℝ)) :=
    (product_integrable η ht).mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
  rw [integral_integral_swap (f := fun x y => heatKernel t (x-y)) hi]
  apply integral_congr_ae
  filter_upwards with y
  apply integral_congr_ae
  filter_upwards with x
  rw [← neg_sub y x, heatKernel_neg]

theorem terminal_heatRead {A : Set ℝ} (ha : MeasurableSet A) {η : FM}
    (reg : η ∈ regularMeasures) :
    Tendsto (fun n => heatRead A (lag n) η) atTop (𝓝 ((η : Measure ℝ).real A)) := by
  let v := recoveredProfile η
  have cv := v.continuous
  have eq : (η : Measure ℝ) = Paths.densityMeasure v := recover_spec reg
  have id (S : Set ℝ) (ms : MeasurableSet S) :
      (∫ x in S, (v x : ℝ)) = (η : Measure ℝ).real S := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => (v x).coe_nonneg)
      (NNReal.continuous_coe.comp cv).aestronglyMeasurable, Measure.real, eq,
      Paths.densityMeasure, withDensity_apply _ ms]
    simp only [ENNReal.ofReal_coe_nnreal]
  have i : Integrable (fun x => (v x : ℝ)) := by
    refine ⟨(NNReal.continuous_coe.comp cv).aestronglyMeasurable,
      hasFiniteIntegral_iff_eNorm.mpr ?_⟩
    have h := measure_lt_top (η : Measure ℝ) univ
    rw [eq, Paths.densityMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at h
    simpa using h
  rw [← id A ha]
  refine set_mass_limit (fun n => HeatStart.integrable η (lag_mem n).1) i
    (fun _ => nonneg _ _) (fun x => (v x).coe_nonneg) ?_ (Regular.heat_trace cv eq) ha
  intro n
  exact (HeatStart.mass η (lag_mem n).1).trans (by simpa using (id univ MeasurableSet.univ).symm :
    (η : Measure ℝ).real univ = ∫ x, (v x : ℝ))

theorem joint_lag_limit (t x : ℝ) (f : ℝ × ℝ → ℝ) (h : ContinuousAt f (t,x)) :
    Tendsto (fun n => f (t+lag n,x)) atTop (𝓝 (f (t,x))) := by
  have hl : Tendsto lag atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ht' : Tendsto (fun n => t + lag n) atTop (𝓝 t) := by simpa using hl.const_add t
  have hx : Tendsto (fun n => (t+lag n,x)) atTop (𝓝 (t,x)) :=
    ht'.prodMk_nhds tendsto_const_nhds
  exact h.tendsto.comp hx

theorem positive_heatRead {A : Set ℝ} (ha : MeasurableSet A) {t : ℝ} (ht : 0 < t) (η : FM) :
    Tendsto (fun n => heatRead A (t+lag n) η) atTop (𝓝 (heatRead A t η)) := by
  refine set_mass_limit (f := fun n => evolve η (t+lag n)) (g := evolve η t)
    (fun n => HeatStart.integrable η (add_pos ht (lag_mem n).1))
    (HeatStart.integrable η ht) (fun _ => nonneg _ _) (nonneg _ _) ?_ ?_ ha
  · intro n
    exact (HeatStart.mass η (add_pos ht (lag_mem n).1)).trans (HeatStart.mass η ht).symm
  intro x
  exact joint_lag_limit t x (fun p => evolve η p.1 p.2) (joint_continuous η ht x)

end Unified.Local18
