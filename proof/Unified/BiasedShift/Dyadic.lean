import Unified.BiasedShift.Monomial
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.OuterMeasure

open Set MeasureTheory Filter
open scoped ENNReal NNReal

namespace Unified.BiasedShift
noncomputable section

theorem dyadic_shell {x : ℝ} (hx : 1 ≤ x) :
    ∃ n : ℕ, (2:ℝ)^n ≤ x ∧ x < 2*(2:ℝ)^n := by
  have he : ∃ n : ℕ, x < (2:ℝ)^n := pow_unbounded_of_one_lt x (by norm_num)
  let n := Nat.find he
  have hn := Nat.find_spec he
  have hn0 : n ≠ 0 := by
    intro h
    change x < (2:ℝ)^n at hn
    rw [h,pow_zero] at hn
    exact (not_lt_of_ge hx) hn
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  refine ⟨k,?_,?_⟩
  · by_contra! hn'
    exact Nat.find_min he (show k < Nat.find he from by change k < n; rw [hk]; exact Nat.lt_succ_self k) hn'
  · change x < (2:ℝ)^n at hn
    rw [hk,pow_succ,mul_comm] at hn
    exact hn

theorem dyadic_geometric (n : ℕ) :
    ((2:ℝ)^n)^(-(1/2:ℝ)) ≤ (3/4:ℝ)^n := by
  have hq : (2:ℝ)^(-(1/2:ℝ)) ≤ 3/4 := by
    have hq0 : 0 ≤ (2:ℝ)^(-(1/2:ℝ)) := Real.rpow_nonneg (by norm_num) _
    have hsq : ((2:ℝ)^(-(1/2:ℝ)))^2 = 1/2 := by
      rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),show -(1/2:ℝ)*(2:ℕ) = -1 by norm_num,Real.rpow_neg_one]
      norm_num
    nlinarith
  rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),mul_comm (n:ℝ),Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast]
  exact pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) hq n

def commonPref (α γ C₀ : ℝ) := pref α γ C₀ + (pref α γ C₀)^(p α/α)*2^(1/α)
def commonTail (α γ C₀ F δ : ℝ) := commonPref α γ C₀ * δ^(cPrime α γ) * F^(-cPrime α γ)

theorem commonTail_nonneg {α γ C₀ F δ : ℝ} (hC : 0 ≤ C₀) (hF : 1 ≤ F) (hδ : 0 < δ) :
    0 ≤ commonTail α γ C₀ F δ := by
  unfold commonTail commonPref pref
  positivity

theorem level_dyadic_bound {α γ C₀ F δ : ℝ} (h : Range α γ) (hC : 0 ≤ C₀)
    (hF : 1 ≤ F) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (n : ℕ) :
    (level α γ F δ ((2:ℝ)^n))^(-α)*cap α γ C₀ F δ ((2:ℝ)^n) +
    (level α γ F δ ((2:ℝ)^n))^(-p α)*(cap α γ C₀ F δ ((2:ℝ)^n))^(p α/α)*
      (2*(2:ℝ)^n)^(1/α) ≤ commonTail α γ C₀ F δ*(3/4:ℝ)^n := by
  have hA : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
  apply (commonRate h hC hF hδ hδ1 hA).trans
  exact mul_le_mul_of_nonneg_left (dyadic_geometric n) (commonTail_nonneg hC hF hδ)

variable {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω)

/-- Dyadic partition uses strict upper endpoint as in the original proof. -/
theorem dyadic_event_test {α γ F δ C : ℝ} (h : Range α γ)
    (hF : 1 ≤ F) (hδ : 0 < δ) (hC : 0 ≤ C)
    {A U : Ω → ℝ} (hA : ∀ᵐ ω ∂Q, 0 ≤ A ω)
    (G : Set Ω)
    (hbound : ∀ n : ℕ, Q (G ∩ {ω | level α γ F δ ((2:ℝ)^n) < U ω ∧ 1+A ω < 2*(2:ℝ)^n}) ≤
      ENNReal.ofReal (C*δ^(cPrime α γ)*F^(-cPrime α γ)) * (ENNReal.ofReal (3/4:ℝ))^n * Q G) :
    Q (G ∩ {ω | level α γ F δ (1+A ω) < U ω}) ≤
      ENNReal.ofReal (4*C*δ^(cPrime α γ)*F^(-cPrime α γ))* Q G := by
  let S := fun n : ℕ => G ∩ {ω | level α γ F δ ((2:ℝ)^n) < U ω ∧ 1+A ω < 2*(2:ℝ)^n}
  have hsub : (G ∩ {ω | level α γ F δ (1+A ω) < U ω}) ≤ᵐ[Q] ⋃ n, S n := by
    filter_upwards [hA] with ω ha hw
    obtain ⟨n,hn,hn'⟩ := dyadic_shell (show 1 ≤ 1+A ω by linarith)
    refine mem_iUnion.mpr ⟨n,hw.1,?_,hn'⟩
    have hle : level α γ F δ ((2:ℝ)^n) ≤ level α γ F δ (1+A ω) := by
      unfold level
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hn (K_pos h).le) (by positivity)
    exact hle.trans_lt hw.2
  refine (measure_mono_ae hsub).trans ((measure_iUnion_le S).trans ?_)
  refine (tsum_le_tsum hbound).trans_eq ?_
  simp_rw [mul_assoc, ← mul_comm (Q G)]
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_mul_left,ENNReal.tsum_geometric]
  norm_num [ENNReal.ofReal_ofNat]
  have he : (1-ENNReal.ofReal (3/4:ℝ))⁻¹ = 4 := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by norm_num : (0:ℝ) ≤ 3/4),
      ← ENNReal.ofReal_inv_of_pos (by norm_num : 0 < (1:ℝ)-3/4)]
    norm_num
  rw [he]
  ring

end
end Unified.BiasedShift
