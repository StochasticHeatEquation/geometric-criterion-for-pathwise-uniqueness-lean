import Unified.DotTakeover.OrdinaryWindowRelativeCompact
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Field.GeomSum

noncomputable section
open MeasureTheory Set Filter Finset SheTheorem Unified
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.OrdinaryWindowLR

def pass (μ : FM) (H B : ℝ) (j : ℕ) (x : ℝ) : Prop :=
  HeatStart.evolve μ H (x-nearShift H (2^j)) ≤ 2*B ∧
  HeatStart.evolve μ H (x+nearShift H (2^j)) ≤ 2*B

def first (μ : FM) (H B : ℝ) (j : ℕ) : Set ℝ :=
  {x | x ∈ Icc (-2:ℝ) 2 ∧ HeatStart.evolve μ H x ≤ B ∧
    pass μ H B j x ∧ ∀ i < j, ¬pass μ H B i x}

theorem first_length (μ : FM) {H B : ℝ} (hH : 0 < H) (hH1 : H ≤ 1) (j : ℕ) :
    volume (first μ H B j) ≤ ENNReal.ofReal (40/(2:ℝ)^j) := by
  cases j with
  | zero =>
    refine (measure_mono (fun _ h => h.1 : first μ H B 0 ⊆ Icc (-2:ℝ) 2)).trans ?_
    rw [Real.volume_Icc]; norm_num
  | succ j =>
    have hsub : first μ H B (j+1) ⊆ exceptional μ H (2^j) B := by
      intro x hx
      refine ⟨hx.1,hx.2.1,?_⟩
      have hn := hx.2.2.2 j (Nat.lt_succ_self j)
      simp only [pass,not_and_or,not_le] at hn
      exact hn
    have h := (measure_mono hsub).trans (neighbor_exception μ hH hH1 (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)))
    convert h using 2
    rw [pow_succ]
    ring

theorem dyadic_last {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1/2) :
    ∃ N : ℕ, (2:ℝ)^N ≤ (Real.sqrt b)⁻¹ ∧ (Real.sqrt b)⁻¹ < (2:ℝ)^(N+1) ∧
      20/(2:ℝ)^N ≤ 40*Real.sqrt b := by
  have hs := Real.sqrt_pos.mpr hb
  have hroot : Real.sqrt b ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  obtain ⟨N,hN,hN'⟩ := exists_nat_pow_near (one_le_inv₀ hs |>.mpr hroot) (by norm_num : (1:ℝ)<2)
  refine ⟨N,hN,hN',?_⟩
  apply (div_le_iff₀ (by positivity : 0 < (2:ℝ)^N)).mpr
  have h := (div_lt_iff₀ hs).mp (show 1/Real.sqrt b < (2:ℝ)^(N+1) by simpa only [one_div] using hN')
  rw [pow_succ] at h
  nlinarith only [h]

theorem dyadic_cover (μ : FM) (H B : ℝ) (N : ℕ) {x : ℝ}
    (hx : x ∈ Icc (-2:ℝ) 2) (hlo : HeatStart.evolve μ H x ≤ B) :
    x ∈ exceptional μ H (2^N) B ∨ ∃ j ≤ N, x ∈ first μ H B j := by
  classical
  by_cases h : ∃ j, j ≤ N ∧ pass μ H B j x
  · have hj := Nat.find_spec h
    refine Or.inr ⟨Nat.find h,hj.1,hx,hlo,hj.2,?_⟩
    intro i hi hip
    exact Nat.find_min h hi ⟨hi.le.trans hj.1,hip⟩
  · left
    refine ⟨hx,hlo,?_⟩
    have z : ¬pass μ H B N x := fun hn => h ⟨N,le_rfl,hn⟩
    simpa only [pass,not_and_or,not_le] using z

theorem dyadic_weight_sum {β : ℝ} (hβ : β < 1) (N : ℕ) :
    ∑ j ∈ Finset.range (N+1), (40/(2:ℝ)^j)*((2:ℝ)^j)^β ≤
      40/(1-2^(β-1)) := by
  have hq : 0 < (2:ℝ)^(β-1) := by positivity
  have hq' : (2:ℝ)^(β-1) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have he (j : ℕ) : (40/(2:ℝ)^j)*((2:ℝ)^j)^β = 40*((2:ℝ)^(β-1))^j := by
    rw [Real.rpow_sub (by norm_num : 0 < (2:ℝ)),Real.rpow_one,div_pow]
    rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num : 0 ≤ (2:ℝ))]
    rw [mul_comm (j:ℝ) β,Real.rpow_mul (by norm_num : 0 ≤ (2:ℝ)),Real.rpow_natCast]
    rw [Real.rpow_natCast]
    ring
  simp_rw [he,← Finset.mul_sum]
  rw [div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [← one_div]
  apply (le_div_iff₀ (sub_pos.mpr hq')).mpr
  rw [geom_sum_mul_neg]
  linarith [pow_nonneg hq.le (N+1)]

theorem log_absorb {A σ τ β : ℝ} (hA : 0 < A) (hσ : 0 < σ) (hst : σ < τ)
    (hβ : 0 < β) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ b : ℝ, 0 < b → b ≤ 1/2 →
      b^τ*(A*Real.log (1/b))^β ≤ K*b^σ := by
  let ε := (τ-σ)/β
  have he : 0 < ε := by dsimp [ε]; positivity
  let K := (A/ε)^β
  refine ⟨K,by dsimp [K]; positivity,fun b hb hb' => ?_⟩
  have h1 : 1 ≤ 1/b := (le_div_iff₀ hb).mpr (by linarith)
  have hl : 0 ≤ Real.log (1/b) := Real.log_nonneg h1
  have hlog := Real.log_le_rpow_div (by positivity : 0 ≤ 1/b) he
  calc
    _ ≤ b^τ * (A*((1/b)^ε/ε))^β := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (mul_nonneg hA.le hl) (mul_le_mul_of_nonneg_left hlog hA.le) hβ.le) (by positivity)
    _ = K*b^σ := by
      rw [show A*((1/b)^ε/ε) = (A/ε)*(1/b)^ε by ring,
        Real.mul_rpow (by positivity : 0 ≤ A/ε) (by positivity),
        ← Real.rpow_mul (by positivity : 0 ≤ 1/b),
        show ε*β = τ-σ by dsimp [ε]; field_simp,
        one_div,Real.inv_rpow hb.le,← Real.rpow_neg hb.le,
        show -(τ-σ) = σ-τ by ring]
      dsimp [K]
      rw [← mul_assoc,mul_comm (b^τ),mul_assoc,← Real.rpow_add hb]
      congr 2
      ring

end Unified.DotTakeover.OrdinaryWindowLR
#print axioms Unified.DotTakeover.OrdinaryWindowLR.first_length
#print axioms Unified.DotTakeover.OrdinaryWindowLR.dyadic_last
#print axioms Unified.DotTakeover.OrdinaryWindowLR.dyadic_cover
#print axioms Unified.DotTakeover.OrdinaryWindowLR.dyadic_weight_sum
#print axioms Unified.DotTakeover.OrdinaryWindowLR.log_absorb
