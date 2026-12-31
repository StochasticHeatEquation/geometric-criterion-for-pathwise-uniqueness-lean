import Unified.Stable
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.Linarith

/-!
The scalar transformation at the start of the absorption-flow proof.
This does not construct the mild solution.
-/

open Set
noncomputable section
namespace Unified.Absorption

/-- Take A = univ and ξ = 1/n for the power approximation.
For a fixed shifted coefficient keep its A and ξ. -/
def cutoff (A : Set ℝ) (n ξ γ y r : ℝ) : ℝ :=
  (Icc (-n) n ∩ A).indicator
    (fun _ ↦ (min (max 0 r) n + ξ) ^ γ - ξ ^ γ) y

variable {n ξ γ c C r s : ℝ}

theorem cutoff_zero (A : Set ℝ) (hn : 0 ≤ n) (ξ γ y : ℝ) : cutoff A n ξ γ y 0 = 0 := by
  simp [cutoff, min_eq_left hn]

theorem measurable_cutoff {A : Set ℝ} (hA : MeasurableSet A) (n ξ γ : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ cutoff A n ξ γ p.1 p.2) := by
  have h := (measurableSet_Icc (a := -n) (b := n)).inter hA
  simp only [cutoff, indicator, ← mem_preimage (f := Prod.fst (α := ℝ) (β := ℝ))]
  exact Measurable.ite (measurable_fst h) (by fun_prop) measurable_const

theorem power_increment (hξ : 0 < ξ) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1)
    (hr : ξ ≤ r) (hrs : r ≤ s) :
    s ^ γ - r ^ γ ≤ γ * ξ ^ (γ - 1) * (s - r) := by
  rcases hrs.eq_or_lt with rfl | h
  · simp
  obtain ⟨z, hz, he⟩ := exists_hasDerivAt_eq_slope (fun x ↦ x ^ γ)
    (fun x ↦ γ * x ^ (γ - 1)) h (Real.continuous_rpow_const hγ).continuousOn
    (fun _ hx ↦ Real.hasDerivAt_rpow_const (.inl (hξ.trans_le (hr.trans hx.1.le)).ne'))
  apply (div_le_iff₀ (sub_pos.mpr h)).mp
  rw [← he]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hξ (hr.trans hz.1.le) (sub_nonpos.mpr hγ')) hγ

theorem cutoff_increment (A : Set ℝ) (y : ℝ) (hn : 0 ≤ n)
    (hξ : 0 < ξ) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (hrs : r ≤ s) :
    cutoff A n ξ γ y s - cutoff A n ξ γ y r ∈ Icc 0 (γ * ξ ^ (γ - 1) * (s - r)) := by
  have hK : 0 ≤ γ * ξ ^ (γ - 1) := mul_nonneg hγ (Real.rpow_nonneg hξ.le _)
  by_cases hy : y ∈ Icc (-n) n ∩ A
  · rw [cutoff, cutoff, indicator_of_mem hy, indicator_of_mem hy, sub_sub_sub_cancel_right]
    have hr : ξ ≤ min (max 0 r) n + ξ := le_add_of_nonneg_left (le_min (le_max_left _ _) hn)
    have hmono : min (max 0 r) n + ξ ≤ min (max 0 s) n + ξ :=
      add_le_add_left (min_le_min (max_le_max le_rfl hrs) le_rfl) _
    refine ⟨sub_nonneg.mpr (Real.rpow_le_rpow (hξ.le.trans hr) hmono hγ),
      (power_increment hξ hγ hγ' hr hmono).trans (mul_le_mul_of_nonneg_left ?_ hK)⟩
    rw [add_sub_add_right_eq_sub]
    have ht := abs_min_sub_min_le_max (max 0 s) n (max 0 r) n
    have hu := abs_max_sub_max_le_max (0 : ℝ) s 0 r
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg (s - r)), abs_of_nonneg (sub_nonneg.mpr hrs)] at hu
    rw [sub_self, abs_zero, max_eq_left (abs_nonneg (max 0 s - max 0 r))] at ht
    exact (le_abs_self _).trans (ht.trans hu)
  · rw [cutoff, cutoff, indicator_of_notMem hy, indicator_of_notMem hy, sub_zero]
    exact ⟨le_rfl, mul_nonneg hK (sub_nonneg.mpr hrs)⟩

def gain (A : Set ℝ) (n ξ γ c C y r : ℝ) := C * r - c * cutoff A n ξ γ y r

theorem gain_increment (A : Set ℝ) (y : ℝ) (hn : 0 ≤ n)
    (hξ : 0 < ξ) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (hc : 0 ≤ c)
    (hC : c * (γ * ξ ^ (γ - 1)) ≤ C) (hrs : r ≤ s) :
    gain A n ξ γ c C y s - gain A n ξ γ c C y r ∈ Icc 0 (C * (s - r)) := by
  have h := cutoff_increment A y hn hξ hγ hγ' hrs
  have hu := (mul_le_mul_of_nonneg_left h.2 hc)
  rw [← mul_assoc] at hu
  have hu' := hu.trans (mul_le_mul_of_nonneg_right hC (sub_nonneg.mpr hrs))
  unfold gain
  constructor <;> linarith [mul_nonneg hc h.1]

theorem gain_nonneg (A : Set ℝ) (y : ℝ) (hn : 0 ≤ n)
    (hξ : 0 < ξ) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (hc : 0 ≤ c)
    (hC : c * (γ * ξ ^ (γ - 1)) ≤ C) (hr : 0 ≤ r) :
    0 ≤ gain A n ξ γ c C y r := by
  have hz : gain A n ξ γ c C y 0 = 0 := by simp [gain, cutoff_zero A hn]
  simpa only [hz, sub_zero] using (gain_increment A y hn hξ hγ hγ' hc hC hr).1

open MeasureTheory

/-- Truncated stable marks. The positive cutoff gives finite mass and first moment. -/
def truncated (a : Stable.Index) (n : ℝ) := (Stable.marks a).restrict (Icc (1/n) n)

theorem truncated_finite (a : Stable.Index) (hn : 0 < n) :
    IsFiniteMeasure (truncated a n) := by
  have hp : 0 < (1/n) / 2 := by positivity
  have h := (Stable.large_moment_iff a 0 hp).mpr (zero_lt_one.trans a.property.1)
  have hi : Integrable (fun _ ↦ (1 : ℝ)) (truncated a n) := by
    have hs : Icc (1/n) n ⊆ Ioi ((1/n) / 2) := fun _ hx ↦
      lt_of_lt_of_le (half_lt_self (by positivity)) hx.1
    simpa [truncated, IntegrableOn] using h.mono_set hs
  exact (integrable_const_iff.mp hi).resolve_left one_ne_zero

def drift (ν : Measure ℝ) := ∫ z, z ∂ν

theorem truncated_first (a : Stable.Index) (hn : 0 < n) :
    Integrable (fun z ↦ z) (truncated a n) ∧ 0 ≤ drift (truncated a n) := by
  constructor
  · have hp : 0 < (1/n) / 2 := by positivity
    exact (Stable.large_first a hp).mono_set fun _ hx ↦
      lt_of_lt_of_le (half_lt_self (by positivity)) hx.1
  · apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (μ := Stable.marks a) (measurableSet_Icc (a := 1/n) (b := n))]
      with z hz using (le_trans (by positivity : 0 ≤ 1/n) hz.1)

/-- Finite-scheme atoms approximating the Gaussian driver. -/
def atoms (n : ℝ) := ENNReal.ofReal (2*n^2) • Measure.dirac (1/n)

theorem atoms_first (hn : 0 < n) :
    Integrable (fun z ↦ z) (atoms n) ∧ drift (atoms n) = 2*n := by
  constructor
  · exact (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top
  · rw [drift, atoms, integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (by positivity),
      smul_eq_mul]
    field_simp

theorem atoms_second (hn : 0 < n) : (∫ z, z^2 ∂atoms n) = 2 := by
  rw [atoms, integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul]
  field_simp

/-- One damped Picard step at a fixed (h,x). The measure μ carries the
positive weight exp(-C(h-r)) p_{h-r}(x-y) on the time-space domain. -/
def step (μ : Measure (ℝ × ℝ)) (A : Set ℝ) (n ξ γ c C start : ℝ) (u : ℝ × ℝ → ℝ) :=
  start + ∫ p, gain A n ξ γ c C p.2 (u p) ∂μ

theorem step_mono (μ : Measure (ℝ × ℝ)) (A : Set ℝ) (hn : 0 ≤ n)
    (hξ : 0 < ξ) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (hc : 0 ≤ c)
    (hC : c * (γ * ξ ^ (γ - 1)) ≤ C) {u v : ℝ × ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (huv : u ≤ᵐ[μ] v)
    (hu : Integrable (fun p ↦ gain A n ξ γ c C p.2 (u p)) μ)
    (hv : Integrable (fun p ↦ gain A n ξ γ c C p.2 (v p)) μ) :
    step μ A n ξ γ c C a u ≤ step μ A n ξ γ c C b v := by
  refine add_le_add hab (integral_mono_ae hu hv ?_)
  filter_upwards [huv] with p hp using
    sub_nonneg.mp (gain_increment A p.2 hn hξ hγ hγ' hc hC hp).1

/-- Cancel the linear drift after the additional semigroup/Fubini identity.
Here μ carries the undamped heat kernel. -/
theorem cancel_damping {μ : Measure ℝ} {d w g : ℝ → ℝ} {v initial weight : ℝ}
    (h₁ : v = weight * initial + ∫ t, d t * (C * w t - c * g t) ∂μ)
    (h₂ : C * (∫ t, w t ∂μ) = (1 - weight) * initial +
      ∫ t, (1 - d t) * (C * w t - c * g t) ∂μ)
    (hw : Integrable w μ) (hg : Integrable g μ)
    (hd : Integrable (fun t ↦ d t * (C * w t - c * g t)) μ) :
    v = initial - c * ∫ t, g t ∂μ := by
  simp only [sub_mul, one_mul] at h₂
  have hi : Integrable (fun t ↦ C * w t - c * g t) μ := (hw.const_mul C).sub (hg.const_mul c)
  rw [integral_sub hi hd,
    integral_sub (hw.const_mul C) (hg.const_mul c), integral_const_mul, integral_const_mul] at h₂
  linarith

end Unified.Absorption
