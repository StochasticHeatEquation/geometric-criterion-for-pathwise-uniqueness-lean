import Unified.DotTakeover.OccupationRate
import Unified.DotTakeover.OrdinaryWindowDyadic
noncomputable section
open MeasureTheory Set Filter Finset ProbabilityTheory
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.SampleUpper
open Unified.DotTakeover.Occupation (bigL tau L_pos tau_pos)
open Unified.DotTakeover.OrdinaryWindowLR (log_absorb)

theorem log_dominated {p β : ℝ} (hp : 0<p) (hβ : 0<β) :
    ∃ K ≥ 0, ∀ u : ℝ, 0<u → u≤1/2 → u^p*(bigL u)^β ≤ K*u^(p/2) := by
  let A := 1+(Real.log 2)⁻¹
  have h2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hA : 0<A := by dsimp [A]; positivity
  obtain ⟨K,hK,hbound⟩ := log_absorb hA (by linarith : 0<p/2) (by linarith : p/2<p) hβ
  refine ⟨K,hK,fun u hu hu' => ?_⟩
  have hl : Real.log 2 ≤ Real.log (1/u) := Real.log_le_log (by norm_num) ((le_div_iff₀ hu).mpr (by linarith))
  have hl' : Real.log u≤0 := Real.log_nonpos hu.le (by linarith)
  have hL : bigL u ≤ A*Real.log (1/u) := by
    unfold bigL
    rw [abs_of_nonpos hl',one_div,Real.log_inv]
    dsimp [A]
    have h : 1≤(Real.log 2)⁻¹*(-Real.log u) := by
      rw [mul_comm,← div_eq_mul_inv]
      apply (le_div_iff₀ h2).mpr
      rw [one_mul]
      simpa [one_div,Real.log_inv] using hl
    nlinarith only [h]
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (L_pos u).le hL hβ.le)
    (Real.rpow_nonneg hu.le _)).trans (hbound u hu hu')

theorem log_power_tendsto {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0))
    (hpos : ∀ᶠ n in atTop, 0<u n) {p β : ℝ} (hp : 0<p) (hβ : 0<β) :
    Tendsto (fun n => (u n)^p*(bigL (u n))^β) atTop (𝓝 0) := by
  obtain ⟨K,hK,hbound⟩ := log_dominated hp hβ
  have hpow : Tendsto (fun n => (u n)^(p/2)) atTop (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (p/2) (Or.inr (by positivity))).tendsto.comp hu
    simpa [Function.comp_def,Real.zero_rpow (by linarith : p/2≠0)] using h
  have hKlim := (tendsto_const_nhds (x:=K)).mul hpow
  have hsmall : ∀ᶠ n in atTop, u n≤1/2 := (hu.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/2)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using hKlim)
  · filter_upwards [hpos] with n hn
    exact mul_nonneg (Real.rpow_nonneg hn.le _) (Real.rpow_nonneg (L_pos _).le _)
  · filter_upwards [hpos,hsmall] with n hn hn'
    exact hbound _ hn hn'

theorem scale_small_identity {u a b σ : ℝ} (hu : 0<u) :
    (u^b)*(tau u)^(-a)*u^σ/(tau u*(u^b)^(1-1/a)) =
      (bigL u)^(2*a+2)*u^(b/a-a-1+σ) := by
  have hL : 0 < bigL u := L_pos u
  have hτ : 0 < tau u := tau_pos hu
  have hb : 0 < u^b := Real.rpow_pos_of_pos hu _
  have he : 0 < (u^b)^(1-1/a) := Real.rpow_pos_of_pos hb _
  have ht : tau u = u*(bigL u)^(-2:ℝ) := by
    unfold tau; rw [Real.rpow_neg hL.le,Real.rpow_two,div_eq_mul_inv]
  rw [ht,Real.mul_rpow hu.le (Real.rpow_nonneg hL.le _),← Real.rpow_mul hL.le,
      ← Real.rpow_mul hu.le,show -2*(-a)=2*a by ring]
  -- Combine the powers after writing the division as a product of inverse powers.
  rw [div_eq_mul_inv,mul_inv,mul_inv,← Real.rpow_neg hL.le,
    ← Real.rpow_neg hu.le,show -(-2:ℝ)=2 by norm_num]
  calc
    _ = ((bigL u)^(2*a)*(bigL u)^(2:ℝ))*(u^b*u^(-a)*u^σ*u⁻¹*u^(-(b*(1-1/a)))) := by ring
    _ = _ := by
      rw [← Real.rpow_add hL,← Real.rpow_neg_one,← Real.rpow_add hu,← Real.rpow_add hu,
        ← Real.rpow_add hu,← Real.rpow_add hu]
      congr 2
      ring

theorem scale_large_identity {u a b : ℝ} (hu : 0<u) :
    Real.sqrt u*tau u/(tau u*(u^b)^(1-1/a)) = u^(1/2-b*(1-1/a)) := by
  have hτ : 0 < tau u := tau_pos hu
  have hb : 0 < u^b := Real.rpow_pos_of_pos hu _
  have he : 0 < (u^b)^(1-1/a) := Real.rpow_pos_of_pos hb _
  rw [show Real.sqrt u*tau u/(tau u*(u^b)^(1-1/a)) = Real.sqrt u/((u^b)^(1-1/a)) by field_simp,
    Real.sqrt_eq_rpow,← Real.rpow_mul hu.le,← Real.rpow_sub hu]

theorem scale_error_identity {u a b M : ℝ} (hu : 0<u) :
    u^M/(tau u*(u^b)^(1-1/a)) = (bigL u)^2*u^(M-1-b*(1-1/a)) := by
  have hL : 0 < bigL u := L_pos u
  have ht : tau u = u*(bigL u)^(-2:ℝ) := by
    unfold tau; rw [Real.rpow_neg hL.le,Real.rpow_two,div_eq_mul_inv]
  rw [ht,← Real.rpow_mul hu.le,div_eq_mul_inv,mul_inv,mul_inv,← Real.rpow_neg hL.le,show -(-2:ℝ)=2 by norm_num,
    ← Real.rpow_neg hu.le]
  calc
    _ = (bigL u)^(2:ℝ)*(u^M*u⁻¹*u^(-(b*(1-1/a)))) := by ring
    _ = _ := by rw [← Real.rpow_neg_one,← Real.rpow_add hu,← Real.rpow_add hu,Real.rpow_two] <;> congr 2 <;> ring

end Unified.DotTakeover.SampleUpper
#print axioms Unified.DotTakeover.SampleUpper.log_power_tendsto
#print axioms Unified.DotTakeover.SampleUpper.scale_small_identity
#print axioms Unified.DotTakeover.SampleUpper.scale_large_identity
#print axioms Unified.DotTakeover.SampleUpper.scale_error_identity

