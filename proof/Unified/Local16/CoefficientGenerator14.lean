import Unified.Local16.CoefficientRates14

/-! Algebra for a finite spatial mesh and independent components evaluated
against the same exponential linear test at their sum. This compares the
instantaneous rate only; it does not assert convex semigroup preservation,
martingale problem uniqueness, or the required stochastic product bound. -/
noncomputable section
open Set Real MeasureTheory
open scoped BigOperators NNReal ENNReal
namespace Unified.Local16.DotCoefficient14

variable {ι κ : Type*} {ξ γ α : ℝ}

def meshLaplace (S : Finset κ) (c v : κ → ℝ) : ℝ :=
  Real.exp (-(∑ j ∈ S, c j*v j))

def meshLaplaceRate (S : Finset κ) (A : Set ℝ) (ξ γ : ℝ)
    (y c d w : κ → ℝ) (rate : ℝ → ℝ) (v : κ → ℝ) : ℝ :=
  ∑ j ∈ S, (d j*v j+w j*rate (c j*Unified.Couple.shifted A ξ γ (y j) (v j)))

/-- The linear drift cancels exactly, regardless of the signs of d. The
same test and nonnegative site weights apply to both sums. This is the
finite-generator coefficient inequality for the actual normalized rate. -/
theorem mesh_rate_sum_le (I : Finset ι) (S : Finset κ) (r : ι → κ → ℝ)
    (hr : ∀ i ∈ I, ∀ j ∈ S, 0 ≤ r i j) (A : Set ℝ) (y c d w : κ → ℝ)
    (hc : ∀ j ∈ S, 0 ≤ c j) (hw : ∀ j ∈ S, 0 ≤ w j)
    (hξ : 0 < ξ) (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (rate : ℝ → ℝ) (hRate : Unified.Clock.PowerRate α rate) :
    ∑ i ∈ I, meshLaplaceRate S A ξ γ y c d w rate (r i) ≤
      meshLaplaceRate S A ξ γ y c d w rate (fun j => ∑ i ∈ I,r i j) := by
  unfold meshLaplaceRate
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j hj
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]
  exact add_le_add le_rfl
    (mul_le_mul_of_nonneg_left
      (rate_finset_sum_original I (fun i => r i j) (fun i hi => hr i hi j hj) A (y j)
        (c j) (hc j hj) hξ ha hg rate hRate) (hw j hj))

/-- Both sides are evaluated at the same total; multiply by the exact same
positive exponential linear test, not individual exponential factors. -/
theorem mesh_laplace_generator_rate_sum_le (I : Finset ι) (S : Finset κ)
    (r : ι → κ → ℝ) (hr : ∀ i ∈ I, ∀ j ∈ S, 0 ≤ r i j)
    (A : Set ℝ) (y c d w : κ → ℝ) (hc : ∀ j ∈ S, 0 ≤ c j)
    (hw : ∀ j ∈ S, 0 ≤ w j)
    (hξ : 0 < ξ) (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (rate : ℝ → ℝ) (hRate : Unified.Clock.PowerRate α rate) :
    meshLaplace S c (fun j => ∑ i ∈ I,r i j) *
      (∑ i ∈ I, meshLaplaceRate S A ξ γ y c d w rate (r i)) ≤
      meshLaplace S c (fun j => ∑ i ∈ I,r i j) *
        meshLaplaceRate S A ξ γ y c d w rate (fun j => ∑ i ∈ I,r i j) :=
  mul_le_mul_of_nonneg_left (mesh_rate_sum_le I S r hr A y c d w hc hw hξ ha hg rate hRate)
    (Real.exp_nonneg _)

theorem mesh_laplace_product (I : Finset ι) (S : Finset κ) (c : κ → ℝ)
    (r : ι → κ → ℝ) :
    ∏ i ∈ I, meshLaplace S c (r i) = meshLaplace S c (fun j => ∑ i ∈ I,r i j) := by
  unfold meshLaplace
  rw [← Real.exp_sum]
  apply congrArg Real.exp
  rw [Finset.sum_neg_distrib]
  congr 1
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum]

/-- Quantitative per-site capped rate discrepancy for the same finite
nonnegative test. It does not require pre-saturation; the explicit right
hand rate defect is bounded by the actual p-moment tail. -/
theorem capped_weighted_rate_tail {N p : ℝ} (I : Finset ι) (r : ι → ℝ)
    (hr : ∀ i ∈ I, 0 ≤ r i) (A : Set ℝ) (y c : ℝ) (hc : 0 ≤ c)
    (hξ : 0 < ξ) (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (hN : 0 < N) (hp : γ*α ≤ p)
    (rate : ℝ → ℝ) (hRate : Unified.Clock.PowerRate α rate) :
    ∑ i ∈ I, rate (c*Unified.Couple.shifted A ξ γ y (min (r i) N)) ≤
      rate (c*Unified.Couple.shifted A ξ γ y (min (∑ i ∈ I,r i) N))+
      c^α*N^(γ*α-p)*(∑ i ∈ I,r i)^p := by
  have hα : 0 ≤ α := (zero_lt_one.trans ha.1).le
  have hγ : 0 ≤ γ := (one_div_nonneg.mpr hα).trans hg.1
  have he (s : ℝ) (hs : 0 ≤ s) : rate (c*Unified.Couple.shifted A ξ γ y (min s N)) =
      c^α*(Unified.Couple.shifted A ξ γ y (min s N))^α := by
    have hn := shifted_nonneg_original A y hξ hγ (le_min hs hN.le)
    rw [hRate _ (mul_nonneg hc hn),Real.mul_rpow hc hn]
  have hsum := capped_power_sum_with_overflow I r hr A y hξ ha hg hN.le
  have herr := overflow_le_moment A y hξ ha hg hN (Finset.sum_nonneg hr) hp
  have hh := hsum.trans (add_le_add le_rfl herr)
  have hmul := mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hc α)
  rw [he _ (Finset.sum_nonneg hr)]
  refine (Finset.sum_le_sum fun i hi => (he (r i) (hr i hi)).le).trans ?_
  rw [← Finset.mul_sum]
  convert hmul using 1 <;> ring

#print axioms mesh_rate_sum_le
#print axioms mesh_laplace_generator_rate_sum_le
#print axioms mesh_laplace_product
#print axioms capped_weighted_rate_tail
end Unified.Local16.DotCoefficient14
