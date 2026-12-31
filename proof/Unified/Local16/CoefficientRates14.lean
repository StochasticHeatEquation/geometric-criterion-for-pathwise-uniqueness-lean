import Unified.Local16.CoefficientCapped14
import Unified.ClockNoise
import Mathlib.Analysis.MeanInequalitiesPow

noncomputable section
open Set Real MeasureTheory
open scoped BigOperators NNReal ENNReal
namespace Unified.Local16.DotCoefficient14
open SHEClosed.Conditional (Scheme coefficient)

variable {ξ γ α : ℝ}

theorem shifted_le_power (A : Set ℝ) (y : ℝ) (hξ : 0 < ξ) (hγ : 0 ≤ γ) (hg : γ ≤ 1)
    {r : ℝ} (hr : 0 ≤ r) : Unified.Couple.shifted A ξ γ y r ≤ r^γ := by
  by_cases hy : y ∈ A
  · rw [shifted_eq_raw A y hy hr]
    unfold raw
    exact sub_le_iff_le_add.mpr (Real.rpow_add_le_add_rpow hr hξ.le hγ hg)
  · simp only [Unified.Couple.shifted,indicator_of_notMem hy]
    positivity

theorem overflow_le_moment (A : Set ℝ) (y : ℝ) (hξ : 0 < ξ)
    (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    {N r p : ℝ} (hN : 0 < N) (hr : 0 ≤ r) (hp : γ*α ≤ p) :
    overflow A ξ γ α y N r ≤ N^(γ*α-p)*r^p := by
  by_cases hcap : r ≤ N
  · rw [overflow_zero_of_le A y hcap]
    positivity
  have hα : 0 < α := zero_lt_one.trans ha.1
  have hγ : 0 ≤ γ := (one_div_nonneg.mpr hα.le).trans hg.1
  have hr' : 0 < r := hN.trans (lt_of_not_ge hcap)
  have hpower := Real.rpow_le_rpow (shifted_nonneg_original A y hξ hγ hr)
    (shifted_le_power A y hξ hγ hg.2.le hr) hα.le
  rw [← Real.rpow_mul hr] at hpower
  calc
    overflow A ξ γ α y N r ≤ (Unified.Couple.shifted A ξ γ y r)^α := by
      unfold overflow
      exact sub_le_self _ (Real.rpow_nonneg (shifted_nonneg_original A y hξ hγ (le_min hr hN.le)) _)
    _ ≤ r^(γ*α) := hpower
    _ = r^(γ*α-p)*r^p := by rw [← Real.rpow_add hr']; congr 1; ring
    _ ≤ N^(γ*α-p)*r^p :=
      mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hN (le_of_not_ge hcap) (sub_nonpos.mpr hp)) (Real.rpow_nonneg hr _)

/-- The physically normalized exponential generator coefficient, for any
common nonnegative test. This makes explicit that the finite rates compare
before multiplying by the common Laplace factor. -/
theorem rate_finset_sum_original {ι : Type*} (I : Finset ι) (r : ι → ℝ)
    (hr : ∀ i ∈ I, 0 ≤ r i) (A : Set ℝ) (y c : ℝ) (hc : 0 ≤ c)
    (hξ : 0 < ξ) (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (rate : ℝ → ℝ) (hRate : Unified.Clock.PowerRate α rate) :
    ∑ i ∈ I, rate (c*Unified.Couple.shifted A ξ γ y (r i)) ≤
      rate (c*Unified.Couple.shifted A ξ γ y (∑ i ∈ I,r i)) := by
  have hα : 0 ≤ α := (zero_lt_one.trans ha.1).le
  have hγ : 0 ≤ γ := (one_div_nonneg.mpr hα).trans hg.1
  have he (s : ℝ) (hs : 0 ≤ s) : rate (c*Unified.Couple.shifted A ξ γ y s) =
      c^α*(Unified.Couple.shifted A ξ γ y s)^α := by
    have hn := shifted_nonneg_original A y hξ hγ hs
    rw [hRate _ (mul_nonneg hc hn),Real.mul_rpow hc hn]
  rw [he _ (Finset.sum_nonneg hr)]
  refine (Finset.sum_le_sum fun i hi => (he (r i) (hr i hi)).le).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (shifted_power_finset_sum_original I r hr A y hξ ha hg)
    (Real.rpow_nonneg hc _)

theorem stable_rate_finset_sum_original {ι : Type*} (I : Finset ι)
    (r : ι → ℝ) (hr : ∀ i ∈ I, 0 ≤ r i) (A : Set ℝ) (y c : ℝ) (hc : 0 ≤ c)
    (hξ : 0 < ξ) (a : Unified.Stable.Index) (hg : 1/a.val ≤ γ ∧ γ < 1) :
    ∑ i ∈ I, Unified.Clock.stableRate a (c*Unified.Couple.shifted A ξ γ y (r i)) ≤
      Unified.Clock.stableRate a (c*Unified.Couple.shifted A ξ γ y (∑ i ∈ I,r i)) :=
  rate_finset_sum_original I r hr A y c hc hξ ⟨a.property.1,a.property.2.le⟩ hg _
    (Unified.Clock.stableRate_power a)

theorem gaussian_rate_finset_sum_original {ι : Type*} (I : Finset ι)
    (r : ι → ℝ) (hr : ∀ i ∈ I, 0 ≤ r i) (A : Set ℝ) (y c : ℝ) (hc : 0 ≤ c)
    (hξ : 0 < ξ) (hg : 1/2 ≤ γ ∧ γ < 1) :
    ∑ i ∈ I, Unified.Clock.gaussianRate (c*Unified.Couple.shifted A ξ γ y (r i)) ≤
      Unified.Clock.gaussianRate (c*Unified.Couple.shifted A ξ γ y (∑ i ∈ I,r i)) :=
  rate_finset_sum_original I r hr A y c hc hξ (α:=2) (by norm_num) hg _
    Unified.Clock.gaussianRate_power

/-- Direct ENNReal inequality for the actual capped finite mark intensity,
at the exact same finite window and total density below the cap. -/
theorem finite_regular_power_sum_no_overflow {ι : Type*} (I : Finset ι)
    (r : ι → ℝ≥0) (A : Set ℝ) (hξ : 0 < ξ) (hA : OrdConnected A)
    (hbound : α < 2 → Bornology.IsBounded A) (hfull : α = 2 → A = univ)
    (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) (n : ℕ) (y : ℝ)
    (hcap : ∑ i ∈ I,r i ≤ (n:ℝ≥0)) :
    ∑ i ∈ I, (coefficient (.regularized ξ hξ A hA hbound hfull) γ n y (r i))^α ≤
      (coefficient (.regularized ξ hξ A hA hbound hfull) γ n y (∑ i ∈ I,r i))^α := by
  let mask := A ∩ {p : ℝ | |p| ≤ n}
  let f (s : ℝ) := (Unified.Couple.shifted mask ξ γ y (min s n))^α
  have hα : 0 ≤ α := (zero_lt_one.trans ha.1).le
  have hγ : 0 ≤ γ := (one_div_nonneg.mpr hα).trans hg.1
  have hf (s : ℝ≥0) : 0 ≤ Unified.Couple.shifted mask ξ γ y (min (s:ℝ) n) :=
    shifted_nonneg_original mask y hξ hγ (le_min s.coe_nonneg (by positivity))
  have he (s : ℝ≥0) : (coefficient (.regularized ξ hξ A hA hbound hfull) γ n y s)^α =
      ENNReal.ofReal (f s) := by
    rw [finite_regular_coefficient_eq A hξ hA hbound hfull n y s,← ENNReal.ofReal_rpow_of_nonneg (hf s) hα]
  simp_rw [he]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => Real.rpow_nonneg (hf (r i)) _)]
  apply ENNReal.ofReal_le_ofReal
  unfold f
  rw [NNReal.coe_sum]
  apply capped_power_sum_no_overflow I (fun i => (r i:ℝ)) (fun i _ => (r i).coe_nonneg)
    mask y hξ ha hg (by positivity)
  exact_mod_cast hcap

#print axioms overflow_le_moment
#print axioms rate_finset_sum_original
#print axioms stable_rate_finset_sum_original
#print axioms gaussian_rate_finset_sum_original
#print axioms finite_regular_power_sum_no_overflow
end Unified.Local16.DotCoefficient14
