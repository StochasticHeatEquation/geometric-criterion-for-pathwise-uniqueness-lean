import Unified.Local16.BiasPrefixGeometry
import Unified.Local16.BiasPrefixProfile
import Unified.Local16.BiasPrefixL2

open MeasureTheory ProbabilityTheory Filter Topology Finset Real
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local16
open SHEUnified.Group09L04
universe v

theorem geometric_log_prefix {c K e C₀ : ℝ} (hc : 0 < c) (hK : 0 < K) (he : 0 < e)
    (he' : e < 1) (hk : 2*K*e ≤ 1) (hC₀ : 0 ≤ C₀) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ {J n : ℕ} {C U : ℝ} {b : ℕ → ℕ → ℝ} {f A : ℕ → ℝ},
      n ≤ J → 0 ≤ C → 0 ≤ U →
      (∀ i l, 1 ≤ i → i ≤ l → l ≤ J → 0 ≤ b i l) →
      (∀ i, 1 ≤ i → i ≤ J → b i J ≤ C₀) →
      (∀ l, 0 ≤ f l) → (∀ l, 0 ≤ A l) →
      (∀ i l, 1 ≤ i → i < l → l ≤ J → b i (l-1)-b i l ≤
        (1+b i l)*(2:ℝ)^(-c*((l:ℝ)-i))*f l*(1+A l)^K) →
      (∀ l ≤ J, ∑ i ∈ Ioc 0 l, (1+(f i)^(2*e)+A i) ≤ C*(l+1+U)) →
      ∑ i ∈ Ioc 0 n, log (1+b i i) ≤ G*(1+C)*(n+1+U) := by
  let r := (2:ℝ)^(-c*e)
  have hr : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hr' : r < 1 := by
    unfold r
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by nlinarith [mul_pos hc he])
  obtain ⟨g,hg,hgeom⟩ := geom_prefix hr hr'
  let G := |log (1+C₀)|+(1/e)*g
  refine ⟨G,by positivity,?_⟩
  intro J n C U b f A hJ hC hU hb hbJ hf ha step pref
  let H (i : ℕ) := 1+(f i)^(2*e)+A i
  have hH (i) : 0 ≤ H i := by dsimp [H]; have := hf i; have := ha i; positivity
  have logb (i : ℕ) (hi : i ∈ Ioc 0 n) :
      log (1+b i i) ≤ log (1+C₀)+(1/e)*∑ l ∈ Ioc i J, r^(l-i)*H l := by
    have hi₁ : 1 ≤ i := by have := (mem_Ioc.mp hi).1; omega
    have hiJ := (mem_Ioc.mp hi).2.trans hJ
    have h := dyadic_log_product hi₁ hiJ hc hK hC₀ he he' hk (b i) f A
      (fun l hil hlJ => hb i l hi₁ hil hlJ) (hbJ i hi₁ hiJ)
      (fun l _ _ => hf l) (fun l _ _ => ha l) (fun l hil hlJ => step i l hi₁ hil hlJ)
    refine h.trans_eq ?_
    congr 1
    congr 1
    apply Finset.sum_congr rfl
    intro l hl
    unfold H r
    rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num : 0 ≤ (2:ℝ)),Nat.cast_sub (mem_Ioc.mp hl).1.le]
  have hsum := Finset.sum_le_sum logb
  rw [Finset.sum_add_distrib,Finset.sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul,← Finset.mul_sum] at hsum
  have h' := hgeom (J := J) (n := n) (H := H) (C := C) (U := U) hJ hC hU hH pref
  have p : 0 ≤ (1/e) := by positivity
  have hlog : log (1+C₀) ≤ |log (1+C₀)| := le_abs_self _
  refine hsum.trans ((add_le_add (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg n)) (mul_le_mul_of_nonneg_left h' p)).trans ?_)
  dsimp [G]
  have hN : 0 ≤ (n:ℝ)+1+U := by positivity
  have h₁ : (n:ℝ) ≤ (1+C)*(n+1+U) := by nlinarith only [hC,hU,mul_nonneg hC hN]
  have h₂ : (1/e)*(C*g*(n+1+U)) ≤ ((1/e)*g)*((1+C)*(n+1+U)) := by
    have hh := mul_le_mul_of_nonneg_left (show C*(n+1+U) ≤ (1+C)*(n+1+U) from mul_le_mul_of_nonneg_right (by linarith) hN)
      (mul_nonneg p hg)
    nlinarith only [hh]
  nlinarith only [mul_le_mul_of_nonneg_left h₁ (abs_nonneg (log (1+C₀))),h₂]

end Unified.Local16
#print axioms Unified.Local16.geometric_log_prefix
