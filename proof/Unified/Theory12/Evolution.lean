import Unified.Theory12.Theorems
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
open MeasureTheory Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12

open scoped Matrix Matrix.Norms.Operator

variable {n : ℕ}

def flux (n : ℕ) (t : ℝ) := semigroup n t * gen (sites n) (1/n)

theorem entry_deriv (i j : sites n) (t : ℝ) :
    HasDerivAt (fun s => semigroup n s i j) (flux n t i j) t := by
  let L : Matrix (sites n) (sites n) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun A => A i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_exp_smul_const (gen (sites n) (1/n)) t)

theorem entry_cont (i j : sites n) : Continuous (fun s => semigroup n s i j) :=
  continuous_iff_continuousAt.mpr fun t => (entry_deriv i j t).continuousAt

theorem flux_cont (i j : sites n) : Continuous (fun s => flux n s i j) := by
  simp only [flux, Matrix.mul_apply]
  exact continuous_finsetSum _ fun k _ => (entry_cont i k).mul continuous_const

theorem entry_back (i j : sites n) (T s : ℝ) :
    HasDerivAt (fun r => semigroup n (T-r) i j) (-flux n (T-s) i j) s := by
  simpa only [Function.comp_def, mul_neg, mul_one, id_eq] using
    (entry_deriv i j (T-s)).comp s ((hasDerivAt_id' s).const_sub T)

theorem flux_primitive (i j : sites n) (T s : ℝ) :
    (∫ r in s..T, flux n (T-r) i j) = semigroup n (T-s) i j - (1 : Matrix _ _ ℝ) i j := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun r => semigroup n (T-r) i j) (f' := fun r => -flux n (T-r) i j)
    (a := s) (b := T) (fun r _ => entry_back i j T r)
    (((flux_cont i j).comp (continuous_const.sub continuous_id)).neg.intervalIntegrable _ _)
  rw [intervalIntegral.integral_neg, sub_self, show semigroup n 0 = 1 by simp [semigroup]] at h
  linarith

def driftPath (x : sites n → ℝ) (X : ℝ → sites n → ℝ) (t : ℝ) (j : sites n) :=
  x j + ∫ s in (0:ℝ)..t, (gen (sites n) (1/n) *ᵥ X s) j

theorem driftPath_deriv (x : sites n → ℝ) {X : ℝ → sites n → ℝ}
    (hc : ∀ i, Continuous fun t => X t i) (j : sites n) (t : ℝ) :
    HasDerivAt (fun r => driftPath x X r j) ((gen (sites n) (1/n) *ᵥ X t) j) t := by
  have hh : Continuous (fun s => (gen (sites n) (1/n) *ᵥ X s) j) := by
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_finsetSum _ fun i _ => continuous_const.mul (hc i)
  exact (intervalIntegral.integral_hasDerivAt_right (hh.intervalIntegrable 0 t)
    hh.stronglyMeasurable.stronglyMeasurableAtFilter hh.continuousAt).const_add _

theorem path_differentiation (x : sites n → ℝ) {X : ℝ → sites n → ℝ}
    (hc : ∀ i, Continuous fun t => X t i) (T t : ℝ) (i : sites n) :
    HasDerivAt (fun r => (semigroup n (T-r) *ᵥ driftPath x X r) i)
      ((flux n (T-t) *ᵥ (X t - driftPath x X t)) i) t := by
  let G := gen (sites n) (1/n)
  have hd := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
    (entry_back i j T t).mul (driftPath_deriv x hc j t))
  rw [Matrix.mulVec_sub, show (flux n (T-t) *ᵥ X t) =
      semigroup n (T-t) *ᵥ (G *ᵥ X t) by rw [Matrix.mulVec_mulVec]; rfl]
  simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Finset.sum_add_distrib, neg_mul,
    Finset.sum_neg_distrib, sub_eq_add_neg, add_comm] at hd ⊢
  exact hd

theorem path_variation (x : sites n → ℝ) {X M : ℝ → sites n → ℝ}
    (hc : ∀ i, Continuous fun t => X t i) {T : ℝ} (hT : 0 ≤ T)
    (he : ∀ t ∈ Set.Icc 0 T, ∀ i, X t i = driftPath x X t i + M t i)
    (i : sites n) :
    X T i = (semigroup n T *ᵥ x) i +
      ∑ j, ((1 : Matrix (sites n) (sites n) ℝ) i j * M T j +
        ∫ s in (0:ℝ)..T, flux n (T-s) i j * M s j) := by
  have hD (j : sites n) : Continuous (fun r => driftPath x X r j) :=
    continuous_iff_continuousAt.mpr fun r => (driftPath_deriv x hc j r).continuousAt
  have hm (j : sites n) : ContinuousOn (fun t => M t j) (Set.Icc 0 T) := by
    apply ((hc j).sub (hD j)).continuousOn.congr
    exact fun t ht => eq_sub_of_add_eq' (he t ht j).symm
  have hi (j : sites n) : IntervalIntegrable (fun s => flux n (T-s) i j * M s j) volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hT]
    exact ((flux_cont i j).comp (continuous_const.sub continuous_id)).continuousOn.mul (hm j)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := fun s => (semigroup n (T-s) *ᵥ driftPath x X s) i)
    (f' := fun s => ∑ j, flux n (T-s) i j * M s j) hT
    (continuous_iff_continuousAt.mpr fun s =>
      (path_differentiation x hc T s i).continuousAt).continuousOn
    (fun s hs => by
      have eq : M s = X s - driftPath x X s := funext fun j =>
        eq_sub_of_add_eq' (he s (Set.Ioo_subset_Icc_self hs) j).symm
      rw [eq]
      exact path_differentiation x hc T s i)
    (by rw [show (fun s => ∑ j, flux n (T-s) i j * M s j) = ∑ j, fun s => flux n (T-s) i j * M s j by ext; simp]; exact IntervalIntegrable.sum Finset.univ fun j _ => hi j)
  rw [intervalIntegral.integral_finsetSum (fun j _ => hi j), sub_self, sub_zero,
    show semigroup n 0 = 1 by simp [semigroup], Matrix.one_mulVec,
    show driftPath x X 0 = x by ext; simp [driftPath]] at h
  rw [Finset.sum_add_distrib, show (∑ j, (1 : Matrix (sites n) (sites n) ℝ) i j * M T j)
    = M T i from congrFun (Matrix.one_mulVec (M T)) i, h, he T ⟨hT, le_rfl⟩ i]
  ring

end Unified.Theory12
