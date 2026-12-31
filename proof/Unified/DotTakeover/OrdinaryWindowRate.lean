import Unified.DotTakeover.OrdinaryWindowDyadic
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section
open MeasureTheory Set Filter Finset SheTheorem Unified
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.OrdinaryWindowLR

def cutoffLog (k b : ℝ) := (k+3)*Real.log (1/b)

theorem cutoff_one {k b : ℝ} (hk : 0 ≤ k) (hb : 0 < b) (hb1 : b ≤ 1/2) :
    1 ≤ cutoffLog k b := by
  have h2 : 2 ≤ 1/b := (le_div_iff₀ hb).mpr (by linarith)
  have hl := Real.log_le_log (by norm_num : (0:ℝ)<2) h2
  have hlog : 1/2 < Real.log (1/b) := (by linarith [Real.log_two_gt_d9] : (1/2:ℝ)<Real.log 2).trans_le hl
  unfold cutoffLog
  nlinarith only [mul_nonneg hk (show 0 ≤ Real.log (1/b) by linarith),hlog]

theorem tail_price {s H c k : ℝ} (hs : 0 < s) (hH : 0 < H) (hc : 0 < c) :
    let b := s/H
    let B := H^k/b
    let L := cutoffLog k b
    (2/c)*s^(-k)*(4*B*Real.exp (-L+1/2)) = ((8/c)*Real.exp (1/2))*b^2 := by
  intro b B L
  have hb : 0 < b := by dsimp [b]; positivity
  have hscale : s^(-k)*H^k = b^(-k) := by
    dsimp [b]
    rw [Real.div_rpow hs.le hH.le,Real.rpow_neg hH.le,div_eq_mul_inv,inv_inv]
  have hexp : Real.exp (-L+1/2) = b^(k+3)*Real.exp (1/2) := by
    dsimp [L,cutoffLog]
    rw [one_div,Real.log_inv,show -((k+3)*(-Real.log b))+1/2 = Real.log b*(k+3)+1/2 by ring,
      Real.exp_add,← Real.rpow_def_of_pos hb]
  rw [hexp]
  dsimp only [B]
  calc
    _ = (8/c)*Real.exp (1/2)*(s^(-k)*H^k)*(b^(k+3)/b) := by ring
    _ = (8/c)*Real.exp (1/2)*(b^(-k)*(b^(k+3)/b)) := by rw [hscale]; ring
    _ = _ := by
      rw [← mul_div_assoc,← Real.rpow_add hb,show -k+(k+3)=3 by ring,Real.rpow_ofNat]
      field_simp

theorem choose_sigma {k σ ρ : ℝ} (hk : 0 ≤ k) (hσ : 0 < σ) (hσρ : σ < ρ)
    (hβ : 2*σ+k/2 < 1) :
    ∃ τ : ℝ, σ < τ ∧ τ < ρ ∧ 0 < 2*τ+k/2 ∧ 2*τ+k/2 < 1 := by
  obtain ⟨τ,h1,h2⟩ := exists_between (show σ < min ρ ((1-k/2)/2) from lt_min hσρ (by linarith))
  refine ⟨τ,h1,h2.trans_le (min_le_left _ _),by linarith,?_⟩
  linarith [h2.trans_le (min_le_right _ _)]

theorem weighted_rate {k σ τ K A E : ℝ} (hk : 0 ≤ k) (hσ : 0 < σ) (hστ : σ < τ)
    (hβ : 2*τ+k/2 < 1) (hK : 0 ≤ K) (hA : 0 ≤ A) (hE : 0 ≤ E) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ b : ℝ, 0 < b → b ≤ 1/2 → ∀ N : ℕ,
      20/(2:ℝ)^N ≤ 40*Real.sqrt b →
      let L := cutoffLog k b
      let β := 2*τ+k/2
      4*(A*b^2+E*b^2)+20/(2:ℝ)^N+
        (∑ j ∈ Finset.range (N+1), (40/(2:ℝ)^j)*(K*b^τ*(L*(2:ℝ)^j)^β)) ≤ M*b^σ := by
  have hβp : 0 < 2*τ+k/2 := by linarith
  let β := 2*τ+k/2
  obtain ⟨D,hD,hlog⟩ := log_absorb (A:=k+3) (by positivity) hσ hστ hβp
  let M0 := K*40/(1-(2:ℝ)^(β-1))
  have hden : 0 < 1-(2:ℝ)^(β-1) := sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by dsimp [β]; linarith))
  have hM0 : 0 ≤ M0 := by dsimp [M0]; positivity
  refine ⟨4*(A+E)+40+M0*D,by positivity,?_⟩
  intro b hb hb1 N hN L β'
  have hL : 0 ≤ L := zero_le_one.trans (cutoff_one hk hb hb1)
  have hbb : b ≤ 1 := by linarith
  have hc : b^2 ≤ b^σ := by
    rw [← Real.rpow_ofNat]
    exact Real.rpow_le_rpow_of_exponent_ge hb hbb (by linarith)
  have hs : Real.sqrt b ≤ b^σ := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge hb hbb (by linarith)
  have hsum : ∑ j ∈ Finset.range (N+1), (40/(2:ℝ)^j)*(K*b^τ*(L*(2:ℝ)^j)^β') ≤
    M0*(b^τ*L^β) := by
    have he (j : ℕ) : (40/(2:ℝ)^j)*(K*b^τ*(L*(2:ℝ)^j)^β') =
        (K*b^τ*L^β)*((40/(2:ℝ)^j)*((2:ℝ)^j)^β) := by
      change _ = _
      rw [Real.mul_rpow hL (by positivity)]
      ring
    simp_rw [he,← Finset.mul_sum]
    calc
      _ ≤ (K*b^τ*L^β)*(40/(1-2^(β-1))) :=
        mul_le_mul_of_nonneg_left (dyadic_weight_sum hβ N) (by positivity)
      _ = _ := by dsimp [M0]; ring
  have hlog' : b^τ * L^β ≤ D*b^σ := hlog b hb hb1
  calc
    _ ≤ 4*(A+E)*b^σ+40*b^σ+M0*(D*b^σ) := by
      apply add_le_add (add_le_add ?_ (hN.trans (mul_le_mul_of_nonneg_left hs (by norm_num))))
        (hsum.trans (mul_le_mul_of_nonneg_left hlog' hM0))
      rw [show 4*(A*b^2+E*b^2) = 4*(A+E)*b^2 by ring]
      exact mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by ring

end Unified.DotTakeover.OrdinaryWindowLR
#print axioms Unified.DotTakeover.OrdinaryWindowLR.cutoff_one
#print axioms Unified.DotTakeover.OrdinaryWindowLR.tail_price
#print axioms Unified.DotTakeover.OrdinaryWindowLR.choose_sigma
#print axioms Unified.DotTakeover.OrdinaryWindowLR.weighted_rate
