import Unified.KernelSeriesProof.ComplexBound
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal BigOperators
namespace Unified.KernelSeriesProof

def inverseSquares (n : ℕ) : ℝ := 1/((n+1:ℕ):ℝ)^2

theorem inverseSquares_summable : Summable inverseSquares := by
  change Summable (fun n : ℕ => 1 / ((n+1:ℕ):ℝ)^2)
  simpa only [one_div] using (summable_nat_add_iff 1).mpr
    ((Real.summable_nat_pow_inv (p:=2)).mpr (by norm_num))

theorem inverseSquares_bound : (∑' n, inverseSquares n) ≤ 5/3 := by
  have hs := inverseSquares_summable
  have htail := (summable_nat_add_iff 5).mpr hs
  have hB (n : ℕ) : inverseSquares (n+5) ≤ 1/((n+5:ℕ):ℝ)-1/((n+6:ℕ):ℝ) := by
    unfold inverseSquares
    push_cast
    have h5 : 0 < (n:ℝ)+5 := by positivity
    have h6 : 0 < (n:ℝ)+6 := by positivity
    field_simp
    nlinarith
  have hT : (∑' n, inverseSquares (n+5)) ≤ 1/5 := by
    apply le_of_tendsto htail.tendsto_sum_tsum_nat
    refine Eventually.of_forall fun k => ?_
    calc
      ∑ n ∈ Finset.range k, inverseSquares (n+5) ≤
          ∑ n ∈ Finset.range k, (1/((n+5:ℕ):ℝ)-1/((n+6:ℕ):ℝ)) := Finset.sum_le_sum fun n _ => hB n
      _ = 1/5 - 1/((k+5:ℕ):ℝ) := by
        convert Finset.sum_range_sub' (fun n : ℕ => 1/((n+5:ℕ):ℝ)) k using 1 <;> norm_num [Nat.add_assoc]
      _ ≤ 1/5 := sub_le_self _ (by positivity)
  rw [← hs.sum_add_tsum_nat_add 5]
  norm_num [inverseSquares,Finset.sum_range_succ] at *
  linarith

def transformed (ρ x : ℝ) : ℝ := (x^(-ρ)-1)/(1-x)
def transformedTerm (ρ : ℝ) (n : ℕ) (x : ℝ) : ℝ := x^((n:ℝ)-ρ)-x^n

theorem transformedTerm_meas (ρ : ℝ) (n : ℕ) : Measurable (transformedTerm ρ n) := by
  unfold transformedTerm
  fun_prop

theorem transformedTerm_nonneg {ρ x : ℝ} (hρ : 0 ≤ ρ) (hx : x ∈ Ioo (0:ℝ) 1) (n : ℕ) :
    0 ≤ transformedTerm ρ n x := by
  rw [transformedTerm,sub_nonneg,← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2.le (sub_le_self _ hρ)

theorem transformed_series {ρ x : ℝ} (hρ : 0 ≤ ρ) (hx : x ∈ Ioo (0:ℝ) 1) :
    HasSum (fun n : ℕ => transformedTerm ρ n x) (transformed ρ x) := by
  have hs := hasSum_geometric_of_lt_one hx.1.le hx.2
  have hh := hs.mul_left (x^(-ρ)-1)
  have hE (n : ℕ) : (x^(-ρ)-1)*x^n = transformedTerm ρ n x := by
    unfold transformedTerm
    rw [sub_mul,one_mul,← Real.rpow_natCast,← Real.rpow_add hx.1]
    congr 2
    ring
  simp only [hE] at hh
  simpa [transformed,div_eq_mul_inv] using hh

theorem transformed_series_enn {ρ x : ℝ} (hρ : 0 ≤ ρ) (hx : x ∈ Ioo (0:ℝ) 1) :
    ENNReal.ofReal (transformed ρ x) = ∑' n, ENNReal.ofReal (transformedTerm ρ n x) := by
  have hs := transformed_series hρ hx
  rw [← hs.tsum_eq]
  exact ENNReal.ofReal_tsum_of_nonneg (transformedTerm_nonneg hρ hx) hs.summable

end Unified.KernelSeriesProof
#print axioms Unified.KernelSeriesProof.inverseSquares_bound
#print axioms Unified.KernelSeriesProof.transformed_series_enn
