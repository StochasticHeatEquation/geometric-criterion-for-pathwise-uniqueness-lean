import Unified.Local16.CoefficientConvex14
import Unified.Local18.JumpPin

noncomputable section
open Set Real MeasureTheory
open scoped BigOperators NNReal ENNReal
namespace Unified.Local16.DotCoefficient14

theorem convex_zero_superadd {f : ℝ → ℝ} (hf : ConvexOn ℝ (Ici 0) f)
    (h0 : f 0 = 0) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    f x + f y ≤ f (x+y) := by
  by_cases hs : x+y=0
  · have hx' : x=0 := by linarith
    have hy' : y=0 := by linarith
    simp [hx',hy',h0]
  let a := x/(x+y)
  let b := y/(x+y)
  have hs' : 0 < x+y := lt_of_le_of_ne (add_nonneg hx hy) (fun h => hs h.symm)
  have ha : 0 ≤ a := div_nonneg hx hs'.le
  have hb : 0 ≤ b := div_nonneg hy hs'.le
  have hab : a+b=1 := by unfold a b; rw [← add_div,div_self hs]
  have ham : a*(x+y)=x := div_mul_cancel₀ _ hs
  have hbm : b*(x+y)=y := div_mul_cancel₀ _ hs
  have h1 := hf.2 (show x+y ∈ Ici 0 from hs'.le) (show (0:ℝ) ∈ Ici 0 from (show (0:ℝ) ≤ 0 from le_rfl)) ha hb hab
  have h2 := hf.2 (show x+y ∈ Ici 0 from hs'.le) (show (0:ℝ) ∈ Ici 0 from (show (0:ℝ) ≤ 0 from le_rfl)) hb ha (by rw [add_comm,hab])
  simp only [smul_eq_mul,mul_zero,add_zero,h0,ham] at h1
  simp only [smul_eq_mul,mul_zero,add_zero,h0,hbm] at h2
  calc
    f x + f y ≤ a*f (x+y)+b*f (x+y) := add_le_add h1 h2
    _ = f (x+y) := by rw [← add_mul,hab,one_mul]

theorem convex_zero_finset_sum {ι : Type*} (s : Finset ι) {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Ici 0) f) (h0 : f 0 = 0) (r : ι → ℝ)
    (hr : ∀ i ∈ s, 0 ≤ r i) : ∑ i ∈ s, f (r i) ≤ f (∑ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h0]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    have hs : ∀ j ∈ s, 0 ≤ r j := fun j hj => hr j (Finset.mem_insert_of_mem hj)
    exact (add_le_add le_rfl (ih hs)).trans
      (convex_zero_superadd (x:=r i) (y:=∑ j ∈ s, r j) hf h0
        (hr i (Finset.mem_insert_self _ _)) (Finset.sum_nonneg hs))

variable {ξ γ α : ℝ}

theorem power_superadd_original (hξ : 0 < ξ) (ha : 1 < α ∧ α ≤ 2)
    (hg : 1/α ≤ γ ∧ γ < 1) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    power ξ γ α x + power ξ γ α y ≤ power ξ γ α (x+y) :=
  convex_zero_superadd (power_convex_original hξ ha hg)
    (power_zero (zero_lt_one.trans ha.1)) hx hy

theorem shifted_eq_raw (A : Set ℝ) (y : ℝ) (hy : y ∈ A) {r : ℝ} (hr : 0 ≤ r) :
    Unified.Couple.shifted A ξ γ y r = raw ξ γ r := by
  simp [Unified.Couple.shifted,hy,max_eq_right hr,raw]

theorem shifted_nonneg_original (A : Set ℝ) (y : ℝ)
    (hξ : 0 < ξ) (hγ : 0 ≤ γ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ Unified.Couple.shifted A ξ γ y r := by
  by_cases hy : y ∈ A
  · rw [shifted_eq_raw A y hy hr]
    exact raw_nonneg hξ hγ hr
  · simp [Unified.Couple.shifted,hy]

theorem shifted_zero (A : Set ℝ) (y : ℝ) :
    Unified.Couple.shifted A ξ γ y 0 = 0 := by
  by_cases hy : y ∈ A <;> simp [Unified.Couple.shifted,hy]

theorem shifted_power_convex_original (A : Set ℝ) (y : ℝ) (hξ : 0 < ξ)
    (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) :
    ConvexOn ℝ (Ici 0) (fun r => (Unified.Couple.shifted A ξ γ y r)^α) := by
  by_cases hy : y ∈ A
  · refine (power_convex_original hξ ha hg).congr ?_
    intro r hr
    change power ξ γ α r = (Unified.Couple.shifted A ξ γ y r)^α
    rw [shifted_eq_raw A y hy hr]
    rfl
  · have hq : α ≠ 0 := (zero_lt_one.trans ha.1).ne'
    simpa only [Unified.Couple.shifted,indicator_of_notMem hy,Real.zero_rpow hq] using
      (convexOn_const (c:=(0:ℝ)) (convex_Ici (0:ℝ)))

theorem shifted_power_superadd_original (A : Set ℝ) (y : ℝ) (hξ : 0 < ξ)
    (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    (Unified.Couple.shifted A ξ γ y r)^α + (Unified.Couple.shifted A ξ γ y s)^α ≤
      (Unified.Couple.shifted A ξ γ y (r+s))^α := by
  apply convex_zero_superadd (shifted_power_convex_original A y hξ ha hg) ?_ hr hs
  rw [shifted_zero A y,Real.zero_rpow (zero_lt_one.trans ha.1).ne']

/-- Exact independent finite noise intensities at a common spatial point.
The physical coefficient mask and ξ are identical for every summand. -/
theorem shifted_power_finset_sum_original {ι : Type*} (I : Finset ι) (r : ι → ℝ)
    (hr : ∀ i ∈ I, 0 ≤ r i) (A : Set ℝ) (y : ℝ) (hξ : 0 < ξ)
    (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) :
    ∑ i ∈ I, (Unified.Couple.shifted A ξ γ y (r i))^α ≤
      (Unified.Couple.shifted A ξ γ y (∑ i ∈ I, r i))^α := by
  apply convex_zero_finset_sum I (shifted_power_convex_original A y hξ ha hg) ?_ r hr
  rw [shifted_zero A y,Real.zero_rpow (zero_lt_one.trans ha.1).ne']

theorem effective_amplitude_le_original {ι : Type*} (I : Finset ι) (r : ι → ℝ)
    (hr : ∀ i ∈ I, 0 ≤ r i) (A : Set ℝ) (y : ℝ) (hξ : 0 < ξ)
    (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) :
    (∑ i ∈ I, (Unified.Couple.shifted A ξ γ y (r i))^α)^(1/α) ≤
      Unified.Couple.shifted A ξ γ y (∑ i ∈ I, r i) := by
  have hα : 0 < α := zero_lt_one.trans ha.1
  have hγ : 0 ≤ γ := (one_div_nonneg.mpr hα.le).trans hg.1
  have hsum : 0 ≤ ∑ i ∈ I, (Unified.Couple.shifted A ξ γ y (r i))^α :=
    Finset.sum_nonneg fun i hi => Real.rpow_nonneg (shifted_nonneg_original A y hξ hγ (hr i hi)) _
  have htotal := shifted_nonneg_original A y hξ hγ (Finset.sum_nonneg hr)
  have hh := Real.rpow_le_rpow hsum (shifted_power_finset_sum_original I r hr A y hξ ha hg)
    (one_div_nonneg.mpr hα.le)
  rw [← Real.rpow_mul htotal,mul_one_div_cancel hα.ne',Real.rpow_one] at hh
  exact hh

theorem shifted_square_finset_sum_original {ι : Type*} (I : Finset ι) (r : ι → ℝ)
    (hr : ∀ i ∈ I, 0 ≤ r i) (A : Set ℝ) (y : ℝ) (hξ : 0 < ξ)
    (hg : 1/2 ≤ γ ∧ γ < 1) :
    ∑ i ∈ I, (Unified.Couple.shifted A ξ γ y (r i))^2 ≤
      (Unified.Couple.shifted A ξ γ y (∑ i ∈ I, r i))^2 := by
  simpa only [Real.rpow_two] using
    shifted_power_finset_sum_original (α:=2) I r hr A y hξ (by norm_num) hg

#print axioms convex_zero_finset_sum
#print axioms shifted_power_convex_original
#print axioms shifted_power_superadd_original
#print axioms shifted_power_finset_sum_original
#print axioms effective_amplitude_le_original
#print axioms shifted_square_finset_sum_original
end Unified.Local16.DotCoefficient14
