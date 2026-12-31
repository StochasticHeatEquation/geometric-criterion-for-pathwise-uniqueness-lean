import Unified.Local16.EntropyPrice
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-! A fractional power whose clock damping dominates half the entropy
drift. Both parameters depend solely on the stable index. -/
open MeasureTheory Set Filter Topology Real Unified.Stable
open scoped ENNReal
noncomputable section
namespace Unified.Local16

def fracNorm (q : ℝ) := Gamma (1-q) / q
def fracRate (a : Index) (q : ℝ) := Gamma (a.val-q) / fracNorm q

theorem fracNorm_pos {q : ℝ} (hq : 0 < q) (hq' : q < 1) : 0 < fracNorm q :=
  div_pos (Gamma_pos_of_pos (sub_pos.mpr hq')) hq

theorem fracRate_pos (a : Index) {q : ℝ} (hq : 0 < q) (hq' : q < 1) :
    0 < fracRate a q :=
  div_pos (Gamma_pos_of_pos (sub_pos.mpr (hq'.trans a.property.1))) (fracNorm_pos hq hq')

theorem fracRate_exists (a : Index) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ (1-q) * (c₁ a / 2) < fracRate a q := by
  let f := fun q : ℝ => q * Gamma (a.val-q) / Gamma (1-q+1)
  have hG {s : ℝ} (hs : 0 < s) : ContinuousAt Gamma s :=
    (differentiableAt_Gamma (fun m => (neg_nonpos.mpr (Nat.cast_nonneg m)).trans_lt hs
      |>.ne')).continuousAt
  have hc : ContinuousAt f 1 := by
    have h : 0 < (1:ℝ)-1+1 := by norm_num
    have ha : ContinuousAt (fun q : ℝ => a.val - q) 1 := by fun_prop
    have hb : ContinuousAt (fun q : ℝ => 1 - q + 1) 1 := by fun_prop
    have h₁ : ContinuousAt (fun q : ℝ => Gamma (a.val-q)) 1 :=
      ContinuousAt.comp (f := fun q : ℝ => a.val-q) (hG (sub_pos.mpr a.property.1)) ha
    have h₂ : ContinuousAt (fun q : ℝ => Gamma (1-q+1)) 1 :=
      ContinuousAt.comp (f := fun q : ℝ => 1-q+1) (hG h) hb
    exact (continuousAt_id.mul h₁).div h₂ (Gamma_pos_of_pos h).ne'
  have he : f 1 = c₁ a := by simp [f,entropy_constant]
  have hp : c₁ a / 2 < f 1 := by rw [he]; exact half_lt_self (log_constants a).1
  have h : ∀ᶠ q in 𝓝[<] (1:ℝ), 0 < q ∧ q < 1 ∧ c₁ a / 2 < f q := by
    filter_upwards [(lt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin,(hc.eventually (lt_mem_nhds hp)).filter_mono nhdsWithin_le_nhds]
        with q hq hq' hf using ⟨hq,hq',hf⟩
  obtain ⟨q,hq,hq',hf⟩ := h.exists
  have h₁ := sub_pos.mpr hq'
  have h₂ := Gamma_pos_of_pos h₁
  refine ⟨q,hq,hq', (mul_lt_mul_of_pos_left hf h₁).trans_eq ?_⟩
  unfold f fracRate fracNorm
  rw [Gamma_add_one h₁.ne']
  field_simp

theorem gamma_mix {r x : ℝ} (hr : 0 < r) (hx : 0 < x) :
    (∫⁻ c in Ioi (0:ℝ), ENNReal.ofReal (c^(r-1) * exp (-(c*x)))) =
      ENNReal.ofReal (Gamma r * x^(-r)) := by
  let g := fun c : ℝ => c^(r-1) * exp (-(x*c))
  have he : (∫ c in Ioi (0:ℝ), g c) = (1/x) ^ r * Gamma r :=
    Real.integral_rpow_mul_exp_neg_mul_Ioi hr hx
  have hi : IntegrableOn g (Ioi (0:ℝ)) :=
    Integrable.of_integral_ne_zero (he.trans_ne
      (mul_pos (Real.rpow_pos_of_pos (one_div_pos.mpr hx) _) (Gamma_pos_of_pos hr)).ne')
  have hn : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with c hc
    exact mul_nonneg (Real.rpow_nonneg (le_of_lt hc) _) (exp_pos _).le
  rw [Real.rpow_neg hx.le,← Real.inv_rpow hx.le,← one_div,mul_comm (Gamma r),
    ← he,ofReal_integral_eq_lintegral_ofReal hi hn]
  exact lintegral_congr fun c => by simp [g,mul_comm c x]

end Unified.Local16
