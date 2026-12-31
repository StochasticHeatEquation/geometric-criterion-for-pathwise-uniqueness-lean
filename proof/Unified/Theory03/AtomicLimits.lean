import Unified.Theory03.AtomicKernel

open MeasureTheory Set Filter SheTheorem
open scoped Topology
noncomputable section
namespace Unified.Theory03.Forward

variable {ι : Type*} [Fintype ι] {x : ι → ℝ} {η : FiniteMeasure ℝ}
    {b d k γ c C : ℝ}

theorem atom_ratio (hη : η.toMeasure = ∑ i, Measure.dirac (x i)) (hk : 0 < k) (i : ι) :
    Tendsto (fun b : ℝ => HeatStart.evolve η b (x i) / b^k) (𝓝[>] 0) atTop := by
  refine tendsto_atTop_mono' _ ?_ (Tendsto.const_mul_atTop (heatKernel_pos one_pos 0)
    (tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.mpr hk)))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with b hb hb'
  change 0 < b at hb
  change b < 1 at hb'
  have hp : heatKernel 1 0 ≤ heatKernel b 0 := by
    simp only [heatKernel, ite_eq_left hb, ite_eq_left one_pos, zero_pow (by decide : 2 ≠ 0),
      neg_zero, zero_div, Real.exp_zero, mul_one]
    exact inv_anti₀ (by positivity) (Real.sqrt_le_sqrt
      (mul_le_of_le_one_right (by positivity) hb'.le))
  change heatKernel 1 0 * b^(-k) ≤ _
  rw [Real.rpow_neg hb.le, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (hp.trans (atom_self hη b i)) (by positivity)

/-- Sum of the fixed-point descent bounds, with normalization a=b^k. -/
theorem atom_zero_sum (hη : η.toMeasure = ∑ i, Measure.dirac (x i))
    (hk : 0 < k) (hg : γ < 1) (hc : 0 < c) (C : ℝ) :
    Tendsto (fun b : ℝ => ∑ i, C * Real.exp (-c *
      (HeatStart.evolve η b (x i) / b^k) ^ (1-γ))) (𝓝[>] 0) (𝓝 0) := by
  have h (i : ι) : Tendsto (fun b : ℝ => C * Real.exp (-c *
      (HeatStart.evolve η b (x i) / b^k) ^ (1-γ))) (𝓝[>] 0) (𝓝 0) := by
    have ht := (tendsto_rpow_atTop (sub_pos.mpr hg)).comp (atom_ratio hη hk i)
    have he := Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) ht)
    simpa only [Function.comp_def, mul_zero] using he.const_mul C
  simpa only [Finset.sum_const_zero] using
    (tendsto_finsetSum Finset.univ (fun i _ => h i))

theorem gap_exp_decay (hd : 0 < d) (p : ℝ) :
    Tendsto (fun b : ℝ => b^p * Real.exp (-(d^2/4)*b⁻¹)) (𝓝[>] 0) (𝓝 0) := by
  simpa only [Function.comp_def, ← Real.rpow_neg_eq_inv_rpow, neg_neg] using
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (-p) (d^2/4)
      (by positivity)).comp tendsto_inv_nhdsGT_zero

theorem gap_pair_decay (hη : η.toMeasure = ∑ i, Measure.dirac (x i))
    (hd : 0 < d) (p : ℝ) (A : ℝ → Set ℝ)
    (ha : ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ y ∈ A b, ∀ i, d ≤ |x i-y|) :
    Tendsto (fun b : ℝ => b^p * gapPair η b (A b)) (𝓝[>] 0) (𝓝 0) := by
  have h := (gap_exp_decay hd p).const_mul ((Fintype.card ι : ℝ) * Real.sqrt 2)
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [self_mem_nhdsWithin, ha] with b hb hs
    have hb' : 0 < b := hb
    exact mul_nonneg (by positivity) (gap_pair_bound hη hb' hd hs).1
  filter_upwards [self_mem_nhdsWithin, ha] with b hb hs
  have hb' : 0 < b := hb
  apply (mul_le_mul_of_nonneg_left (gap_pair_bound hη hb' hd hs).2
    (by positivity : 0 ≤ b^p)).trans_eq
  ring

#check atom_ratio
#print axioms atom_ratio
#check atom_zero_sum
#print axioms atom_zero_sum
#check gap_exp_decay
#print axioms gap_exp_decay
#check gap_pair_decay
#print axioms gap_pair_decay
end Unified.Theory03.Forward
