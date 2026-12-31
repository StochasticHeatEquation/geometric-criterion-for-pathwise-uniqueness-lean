import Unified.Local16.CoefficientFinite14
import Actual.Scheme

/-! The actual finite marked coefficient is capped in density and spatial
range. A global convexity claim for this capped map would be false.
The following lemmas isolate precisely the uncapped total and the
nonnegative saturation error; an exact finite bound holds before saturation. -/
noncomputable section
open Set Real MeasureTheory
open scoped BigOperators NNReal ENNReal
namespace Unified.Local16.DotCoefficient14
open SHEClosed.Conditional (Scheme coefficient)
open SHEClosed.Actual (amplitude)

variable {ξ γ α : ℝ}

theorem shifted_power_mono_original (A : Set ℝ) (y : ℝ) (hξ : 0 < ξ)
    (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) :
    (Unified.Couple.shifted A ξ γ y r)^α ≤ (Unified.Couple.shifted A ξ γ y s)^α := by
  have hα : 0 < α := zero_lt_one.trans ha.1
  have hγ : 0 ≤ γ := (one_div_nonneg.mpr hα.le).trans hg.1
  have hmono := (Unified.Couple.shifted_increment A y hξ hγ hg.2.le hrs).1
  exact Real.rpow_le_rpow (shifted_nonneg_original A y hξ hγ hr)
    (sub_nonneg.mp hmono) hα.le

theorem actual_amplitude_eq_shifted {Ω : Type*} (A : Set ℝ) (hξ : 0 < ξ)
    (hA : OrdConnected A) (hbound : α < 2 → Bornology.IsBounded A)
    (hfull : α = 2 → A = univ) (hγ : 0 ≤ γ) (v : Unified.Paths.Field Ω)
    (t : ℝ≥0) (ω : Ω) (y : ℝ) :
    (amplitude (.regularized ξ hξ A hA hbound hfull) γ v t ω y : ℝ) =
      Unified.Couple.shifted A ξ γ y (v t ω y) := by
  have hr : 0 ≤ (v t ω y:ℝ) := (v t ω y).coe_nonneg
  by_cases hy : y ∈ A
  · simp only [amplitude,if_pos hy,Unified.Couple.shifted,indicator_of_mem hy,max_eq_right hr]
    exact Real.coe_toNNReal _ (raw_nonneg hξ hγ hr)
  · simp [amplitude,Unified.Couple.shifted,hy]

/-- Physical finite sum of the actual (uncapped) amplitudes of the original
regularized SHE, at the same spacetime sample and coefficient mask. -/
theorem actual_amplitude_finset_sum {Ω ι : Type*} (I : Finset ι)
    (V : ι → Unified.Paths.Field Ω) (A : Set ℝ) (y : ℝ) (hξ : 0 < ξ)
    (hA : OrdConnected A) (hbound : α < 2 → Bornology.IsBounded A)
    (hfull : α = 2 → A = univ) (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (t : ℝ≥0) (ω : Ω) :
    ∑ i ∈ I, (amplitude (.regularized ξ hξ A hA hbound hfull) γ (V i) t ω y : ℝ)^α ≤
      (amplitude (.regularized ξ hξ A hA hbound hfull) γ
        (fun s z p => ∑ i ∈ I, V i s z p) t ω y : ℝ)^α := by
  have hγ : 0 ≤ γ := (one_div_nonneg.mpr (zero_lt_one.trans ha.1).le).trans hg.1
  simp_rw [actual_amplitude_eq_shifted A hξ hA hbound hfull hγ]
  rw [NNReal.coe_sum]
  exact shifted_power_finset_sum_original I (fun i => (V i t ω y:ℝ))
    (fun i _ => (V i t ω y).coe_nonneg) A y hξ ha hg

/-- Exact identity of the actual finite scheme coefficient with the
separately capped density and the simultaneous spatial cutoff. -/
theorem finite_regular_coefficient_eq (A : Set ℝ) (hξ : 0 < ξ) (hA : OrdConnected A)
    (hbound : α < 2 → Bornology.IsBounded A) (hfull : α = 2 → A = univ)
    (n : ℕ) (y : ℝ) (r : ℝ≥0) :
    coefficient (.regularized ξ hξ A hA hbound hfull) γ n y r =
      ENNReal.ofReal (Unified.Couple.shifted (A ∩ {p : ℝ | |p| ≤ n}) ξ γ y (min (r:ℝ) n)) := by
  classical
  have hr : 0 ≤ min (r:ℝ) n := le_min r.coe_nonneg (by positivity)
  by_cases hy : y ∈ A <;> by_cases hn : |y| ≤ (n:ℝ) <;>
    simp [coefficient,Unified.Couple.shifted,hy,hn,max_eq_right hr]

/-- For arbitrary inputs, the sum of capped actual coefficients is bounded
by the original uncapped coefficient at the total mass. -/
theorem capped_power_sum_le_uncapped {ι : Type*} (I : Finset ι) (r : ι → ℝ)
    (hr : ∀ i ∈ I, 0 ≤ r i) (A : Set ℝ) (y : ℝ) (hξ : 0 < ξ)
    (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) {N : ℝ} (hN : 0 ≤ N) :
    ∑ i ∈ I, (Unified.Couple.shifted A ξ γ y (min (r i) N))^α ≤
      (Unified.Couple.shifted A ξ γ y (∑ i ∈ I, r i))^α := by
  refine (Finset.sum_le_sum fun i hi => shifted_power_mono_original A y hξ ha hg
    (le_min (hr i hi) hN) (min_le_left _ _)).trans
      (shifted_power_finset_sum_original I r hr A y hξ ha hg)

/-- The exact nonnegative cap overflow, without pretending the capped
coefficient itself is convex. -/
def overflow (A : Set ℝ) (ξ γ α y N r : ℝ) : ℝ :=
    (Unified.Couple.shifted A ξ γ y r)^α -
      (Unified.Couple.shifted A ξ γ y (min r N))^α

theorem overflow_nonneg (A : Set ℝ) (y : ℝ) (hξ : 0 < ξ)
    (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    {N r : ℝ} (hN : 0 ≤ N) (hr : 0 ≤ r) :
    0 ≤ overflow A ξ γ α y N r :=
  sub_nonneg.mpr (shifted_power_mono_original A y hξ ha hg (le_min hr hN) (min_le_left _ _))

theorem overflow_zero_of_le (A : Set ℝ) (y : ℝ) {N r : ℝ} (h : r ≤ N) :
    overflow A ξ γ α y N r = 0 := by simp [overflow,min_eq_left h]

theorem capped_power_sum_with_overflow {ι : Type*} (I : Finset ι) (r : ι → ℝ)
    (hr : ∀ i ∈ I, 0 ≤ r i) (A : Set ℝ) (y : ℝ) (hξ : 0 < ξ)
    (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) {N : ℝ} (hN : 0 ≤ N) :
    ∑ i ∈ I, (Unified.Couple.shifted A ξ γ y (min (r i) N))^α ≤
        (Unified.Couple.shifted A ξ γ y (min (∑ i ∈ I, r i) N))^α +
          overflow A ξ γ α y N (∑ i ∈ I, r i) := by
  unfold overflow
  have hh := capped_power_sum_le_uncapped I r hr A y hξ ha hg hN
  linarith

theorem capped_power_sum_no_overflow {ι : Type*} (I : Finset ι) (r : ι → ℝ)
    (hr : ∀ i ∈ I, 0 ≤ r i) (A : Set ℝ) (y : ℝ) (hξ : 0 < ξ)
    (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) {N : ℝ} (hN : 0 ≤ N)
    (hcap : ∑ i ∈ I,r i ≤ N) :
    ∑ i ∈ I, (Unified.Couple.shifted A ξ γ y (min (r i) N))^α ≤
      (Unified.Couple.shifted A ξ γ y (min (∑ i ∈ I,r i) N))^α := by
  simpa only [overflow_zero_of_le A y hcap,add_zero] using
    capped_power_sum_with_overflow I r hr A y hξ ha hg hN

#print axioms actual_amplitude_finset_sum
#print axioms finite_regular_coefficient_eq
#print axioms overflow_nonneg
#print axioms capped_power_sum_with_overflow
#print axioms capped_power_sum_no_overflow
end Unified.Local16.DotCoefficient14
