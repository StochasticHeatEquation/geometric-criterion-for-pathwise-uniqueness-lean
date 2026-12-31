import Unified.Local16.AncestorFinalFinite14

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology SheTheorem
open Unified Unified.Local16 Unified.Local16.Strong
open scoped NNReal ENNReal ProbabilityTheory
namespace Unified.Local16.Ancestor14
open Exterior

def terminalScale (a : ℝ) (N : ℕ) := (h N)^a

theorem terminalScale_pos (a : ℝ) (N : ℕ) : 0 < terminalScale a N :=
  Real.rpow_pos_of_pos (hp N) _

theorem terminalScale_inv (a : ℝ) (N : ℕ) :
    (terminalScale a N)⁻¹ = Real.exp ((N:ℝ)*a*Real.log 2) := by
  rw [terminalScale,Real.rpow_def_of_pos (hp N),← Real.exp_neg,Exterior.h,Real.log_pow]
  have hlog : Real.log (1/2:ℝ) = -Real.log 2 := by
    rw [Real.log_div (by norm_num : (1:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0),Real.log_one,zero_sub]
  rw [hlog]
  congr 1
  ring

theorem exterior_choice (a : ℝ) (ha : 0 ≤ a) :
    ∃ L : ℝ, 1 < L ∧ ∀ N : ℕ,
      Real.exp ((N:ℝ)-(1/2048:ℝ)*(L-1)^2*N) / terminalScale a N ≤ Real.exp (-(N:ℝ)) := by
  let q := a*Real.log 2+2
  have hq : 2 ≤ q := le_add_of_nonneg_left (mul_nonneg ha (Real.log_nonneg (by norm_num)))
  let L := 2+2048*q
  have hL : 1 < L := by dsimp [L]; linarith
  have hcost : q ≤ (1/2048:ℝ)*(L-1)^2 := by
    dsimp [L]
    nlinarith [sq_nonneg q]
  refine ⟨L,hL,fun N => ?_⟩
  rw [div_eq_mul_inv,terminalScale_inv,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_right hcost (show (0:ℝ) ≤ N by positivity)
  dsimp [q] at h
  nlinarith

/-- Choose the original weighted high-count exponent B before selecting
its C₃ and K. This choice is uniform in all grid sizes. -/
theorem high_choice (a : ℝ) (ha : 0 ≤ a) :
    ∃ B : ℝ, 0 < B ∧ ∀ (K : ℝ) (N : ℕ),
      (K*2^N*Real.exp (-B*((N:ℝ)/8-1)))/terminalScale a N =
        K*Real.exp B*Real.exp (-(N:ℝ)) := by
  let B := 8*((a+1)*Real.log 2+1)
  have hB : 0 < B := by
    dsimp [B]
    have hlog := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
    positivity
  refine ⟨B,hB,fun K N => ?_⟩
  have hpow : (2:ℝ)^N = Real.exp ((N:ℝ)*Real.log 2) := by
    rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 2)]
  rw [div_eq_mul_inv,terminalScale_inv,hpow]
  calc
    _ = K * Real.exp ((N:ℝ)*Real.log 2 + (-B*((N:ℝ)/8-1)) + (N:ℝ)*a*Real.log 2) := by
      rw [Real.exp_add,Real.exp_add]
      ring
    _ = K * Real.exp (B+(-(N:ℝ))) := by
      congr 2
      dsimp [B]
      ring
    _ = _ := by rw [Real.exp_add,mul_assoc]

theorem exp_nat_neg_zero : Tendsto (fun N : ℕ => Real.exp (-(N:ℝ))) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))

/-- Both bad-weight budgets can be made small with uniform L and B,
then one chooses the weighted-high-count K and fixed coarse lower c.
No dependence of L on the regularization, center, or grid size. -/
theorem uniform_bad_budgets (a : ℝ) (ha : 0 ≤ a) :
    ∃ L B : ℝ, 1 < L ∧ 0 < B ∧ ∀ (K c : ℝ), 0 ≤ K → 0 < c →
      ∀ᶠ N : ℕ in atTop, 6 ≤ N ∧
        Real.exp ((N:ℝ)-(1/2048:ℝ)*(L-1)^2*N)/terminalScale a N ≤ c/4 ∧
        K*2^N*Real.exp (-B*((N:ℝ)/8-1)) ≤ terminalScale a N*(c/4) := by
  obtain ⟨L,hL,hout⟩ := exterior_choice a ha
  obtain ⟨B,hB,hhigh⟩ := high_choice a ha
  refine ⟨L,B,hL,hB,?_⟩
  intro K c hK hc
  have htail : Tendsto (fun N : ℕ => K*Real.exp B*Real.exp (-(N:ℝ))) atTop (𝓝 0) := by
    simpa using exp_nat_neg_zero.const_mul (K*Real.exp B)
  filter_upwards [eventually_ge_atTop (6:ℕ),exp_nat_neg_zero.eventually
      (Iio_mem_nhds (show 0 < c/4 by positivity)),
      htail.eventually (Iio_mem_nhds (show 0 < c/4 by positivity))] with N hn ho hh
  refine ⟨hn,(hout N).trans ho.le,?_⟩
  have he := (hhigh K N).trans_le hh.le
  exact (div_le_iff₀ (terminalScale_pos a N)).mp he |>.trans_eq (by ring)

/-- For a fixed original dyadic grid, finitely many parents amplify the
paper's uniform o_n(m) errors only by a fixed finite coefficient. -/
theorem ancestor_error_zero (N : ℕ) (C : ℝ) (e : ℕ → ℕ → ℝ) (m : ℕ → ℝ)
    (h : ∀ i ∈ late N, Tendsto (fun n => e n (i-3)/m n) atTop (𝓝 0)) :
    Tendsto (fun n => (∑ i ∈ late N, (2^(i-3):ℝ)*(e n (i-3)/m n))/C) atTop (𝓝 0) := by
  have hh (i : ℕ) (hi : i ∈ late N) :
      Tendsto (fun n => (2^(i-3):ℝ)*(e n (i-3)/m n)) atTop (𝓝 0) := by
    simpa using (h i hi).const_mul (2^(i-3):ℝ)
  have hsum : Tendsto (fun n => ∑ i ∈ late N, (2^(i-3):ℝ)*(e n (i-3)/m n)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (late N) hh
  simpa using hsum.div_const C

#print axioms terminalScale_inv
#print axioms exterior_choice
#print axioms high_choice
#print axioms uniform_bad_budgets
#print axioms ancestor_error_zero
end Unified.Local16.Ancestor14
