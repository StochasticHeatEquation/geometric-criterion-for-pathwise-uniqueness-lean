import Unified.Local18.Kernel
import Unified.HeatStart

/-!
Deterministic truncation for the upper estimate of the unit hit probability.
The two parts of the original finite measure are restrictions to a closed
interval and its complement. In particular atoms on the cut are retained.
-/
noncomputable section
open MeasureTheory Set SheTheorem

namespace Unified.Local18

local notation "FM" => FiniteMeasure ℝ

/-- The same integral as CriticalGeometry.heatMoment (OffBox.lean, 24c8b2aa). -/
def moment (μ : FM) (t : ℝ) : ℝ := ∫ y, heatKernel t y ∂(μ : Measure ℝ)

theorem moment_nonneg (μ : FM) (t : ℝ) : 0 ≤ moment μ t :=
  integral_nonneg fun _ => heatKernel_nonneg _ _

theorem kernel_integrable (μ : FM) {t : ℝ} (ht : 0 < t) :
    Integrable (heatKernel t) (μ : Measure ℝ) := by
  simpa only [zero_sub, heatKernel_neg] using HeatStart.slice_integrable μ ht 0

theorem narrow_moment (μ : FM) {t : ℝ} (ht : 1 ≤ t) (ht' : t ≤ 4) :
    moment μ t ≤ Real.sqrt 128 * moment μ 128 := by
  rw [moment, moment, ← integral_const_mul]
  exact integral_mono (kernel_integrable μ (by linarith))
    ((kernel_integrable μ (by norm_num : (0 : ℝ) < 128)).const_mul _)
    (narrow_kernel ht ht')

def window (μ : FM) : Set ℝ := Icc (-(radius (moment μ 1))) (radius (moment μ 1))

def retained (μ : FM) : FM := μ.restrict (window μ)

def discarded (μ : FM) : FM := μ.restrict (window μ)ᶜ

theorem retained_add_discarded (μ : FM) : retained μ + discarded μ = μ := by
  rw [retained, discarded, ← FiniteMeasure.restrict_union disjoint_compl_right
    (show MeasurableSet (window μ)ᶜ from measurableSet_Icc.compl),
    union_compl_self, FiniteMeasure.restrict_univ]

theorem moment_split (μ : FM) {t : ℝ} (ht : 0 < t) :
    moment (retained μ) t + moment (discarded μ) t = moment μ t :=
  integral_add_compl (show MeasurableSet (window μ) from measurableSet_Icc)
    (kernel_integrable μ ht)

theorem moment_restrict_le (μ : FM) (A : Set ℝ) {t : ℝ} (ht : 0 < t) :
    moment (μ.restrict A) t ≤ moment μ t :=
  integral_mono_measure Measure.restrict_le_self
    (ae_of_all _ fun _ => heatKernel_nonneg _ _) (kernel_integrable μ ht)

/-- No growth hypothesis on Y is needed for the weighted tail estimate. -/
theorem tail_paid (μ : FM) {t : ℝ} (ht : 1 ≤ t) (ht' : t ≤ 4) :
    moment (discarded μ) t * (1 + moment μ 1) ^ 44 ≤ Real.sqrt 128 * moment μ 128 := by
  have hu : moment (discarded μ) 128 ≤ moment μ 128 :=
    moment_restrict_le μ _ (by norm_num)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (Real.sqrt_nonneg _))
  simp only [moment]
  rw [← integral_mul_const, ← integral_const_mul]
  refine integral_mono_ae ((kernel_integrable _ (by linarith : 0 < t)).mul_const _)
    ((kernel_integrable _ (by norm_num : (0 : ℝ) < 128)).const_mul _) ?_
  have h : ∀ᵐ y ∂(discarded μ : Measure ℝ), y ∈ (window μ)ᶜ :=
    ae_restrict_mem (show MeasurableSet (window μ)ᶜ from measurableSet_Icc.compl)
  filter_upwards [h] with y hy
  exact outside_kernel ht ht' (moment_nonneg μ 1)
    (not_lt.mp (fun a => hy (abs_le.mp a.le)))

/-- Uniform bound including Z = 0. In particular this controls the p₄
cost of the discarded start and the p₁ lost in the heat mean. -/
theorem tail_bound (μ : FM) (hy : moment μ 128 ≤ (1 + moment μ 1) ^ 32)
    {t : ℝ} (ht : 1 ≤ t) (ht' : t ≤ 4) :
    moment (discarded μ) t ≤ 12 / (1 + moment μ 1) ^ 12 := by
  have hz := moment_nonneg μ 1
  rw [le_div_iff₀ (by positivity)]
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < (1 + moment μ 1) ^ 32)).mp
  rw [mul_assoc, ← pow_add]
  exact (tail_paid μ ht ht').trans (mul_le_mul
    (Real.sqrt_le_iff.mpr (by norm_num : (0 : ℝ) ≤ 12 ∧ (128 : ℝ) ≤ 12 ^ 2))
    hy (moment_nonneg μ _) (by norm_num))

theorem retained_half (μ : FM) (hz : 24 ≤ moment μ 1)
    (hy : moment μ 128 ≤ (1 + moment μ 1) ^ 32) :
    moment μ 1 / 2 ≤ moment (retained μ) 1 := by
  have h := tail_bound μ hy (t := 1) le_rfl (by norm_num)
  have hd : 1 ≤ (1 + moment μ 1) ^ 12 := one_le_pow₀ (by linarith)
  have b := h.trans (div_le_self (by norm_num) hd)
  linarith only [b, hz, moment_split μ zero_lt_one]

theorem retained_mass_paid (μ : FM) :
    (retained μ : Measure ℝ).real univ * heatKernel 128 0 ≤
      (1 + moment μ 1) ^ 4 * moment μ 128 := by
  have hu : moment (retained μ) 128 ≤ moment μ 128 :=
    moment_restrict_le μ _ (by norm_num)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (by positivity))
  simp only [moment]
  rw [← integral_const_mul]
  have h : ∀ᵐ y ∂(retained μ : Measure ℝ), y ∈ window μ :=
    ae_restrict_mem (show MeasurableSet (window μ) from measurableSet_Icc)
  have e := integral_mono_ae (integrable_const (μ := (retained μ : Measure ℝ))
    (heatKernel 128 0)) ((kernel_integrable (retained μ)
      (by norm_num : (0 : ℝ) < 128)).const_mul ((1 + moment μ 1) ^ 4))
    (h.mono fun _ hy => inside_wide (moment_nonneg μ 1) (abs_le.mpr hy))
  rwa [integral_const, smul_eq_mul] at e

theorem retained_mass (μ : FM) (hy : moment μ 128 ≤ (1 + moment μ 1) ^ 32) :
    (retained μ : Measure ℝ).real univ ≤ (1 + moment μ 1) ^ 36 / heatKernel 128 0 := by
  rw [le_div_iff₀ (heatKernel_pos (by norm_num) _)]
  refine (retained_mass_paid μ).trans ?_
  rw [show (36 : ℕ) = 4 + 32 by decide, pow_add]
  exact mul_le_mul_of_nonneg_left hy (by positivity)

theorem retained_shift (μ : FM) {x : ℝ} (hx : |x| ≤ 2) :
    Real.exp (-2 * radius (moment μ 1) - 2) * moment (retained μ) 1 ≤
      HeatStart.evolve (retained μ) 1 x := by
  simp only [moment, HeatStart.evolve]
  rw [← integral_const_mul]
  refine integral_mono_ae ((kernel_integrable _ zero_lt_one).const_mul _)
    (HeatStart.slice_integrable _ zero_lt_one _) ?_
  have h : ∀ᵐ y ∂(retained μ : Measure ℝ), y ∈ window μ :=
    ae_restrict_mem (show MeasurableSet (window μ) from measurableSet_Icc)
  exact h.mono fun _ hy => inside_shift hx (abs_le.mpr hy)

theorem retained_heat (μ : FM) (hz : threshold ≤ moment μ 1)
    (hy : moment μ 128 ≤ (1 + moment μ 1) ^ 32) {x : ℝ} (hx : |x| ≤ 2) :
    Real.sqrt (moment μ 1) / 4 ≤ HeatStart.evolve (retained μ) 1 x :=
  (shift_lower hz).trans ((mul_le_mul_of_nonneg_left (retained_half μ (threshold_le hz) hy)
    (Real.exp_pos _).le).trans (retained_shift μ hx))

/-- All constants are fixed before choosing the start, and the same cut
works for every spatial point. No total mass bound on the original μ. -/
theorem truncation (μ : FM) (hz : threshold ≤ moment μ 1)
    (hy : moment μ 128 ≤ (1 + moment μ 1) ^ 32) :
    retained μ + discarded μ = μ ∧
    moment (discarded μ) 4 ≤ 12 / (1 + moment μ 1) ^ 12 ∧
    (retained μ : Measure ℝ).real univ ≤ (1 + moment μ 1) ^ 36 / heatKernel 128 0 ∧
    moment μ 1 / 2 ≤ moment (retained μ) 1 ∧
    ∀ x : ℝ, |x| ≤ 2 → Real.sqrt (moment μ 1) / 4 ≤ HeatStart.evolve (retained μ) 1 x :=
  ⟨retained_add_discarded μ, tail_bound μ hy (by norm_num) le_rfl, retained_mass μ hy,
    retained_half μ (threshold_le hz) hy, fun _ hx => retained_heat μ hz hy hx⟩

end Unified.Local18
