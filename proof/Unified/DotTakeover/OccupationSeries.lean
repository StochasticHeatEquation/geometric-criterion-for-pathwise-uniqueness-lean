import Unified.DotTakeover.OccupationCore
import Unified.DotTakeover.OccupationFirst
import Unified.DotTakeover.OrdinaryWindowDyadic
noncomputable section
open MeasureTheory Set Filter Finset ProbabilityTheory
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.Occupation

theorem lag_weight (J : ℕ) {a η Δ : ℝ} (ha : 1 ≤ a) (hη : 0 < η)
    (hΔ : Δ = η^(1/a)) :
    (∑ i ∈ Finset.Icc 1 J, η*((i:ℝ)*Δ)^(-a)) ≤ 1 + Real.log J := by
  have hD : 0 < Δ := hΔ.symm ▸ Real.rpow_pos_of_pos hη _
  have he : Δ^(-a) = η⁻¹ := by
    rw [hΔ,← Real.rpow_mul hη.le,show 1/a*(-a) = -1 by field_simp <;> ring]
    rw [Real.rpow_neg_one]
  calc
    _ ≤ ∑ i ∈ Finset.Icc 1 J, (i:ℝ)⁻¹ := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : 1 ≤ (i:ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hi).1
      rw [Real.mul_rpow (by positivity : 0 ≤ (i:ℝ)) hD.le,he,show η*((i:ℝ)^(-a)*η⁻¹) = (i:ℝ)^(-a) by field_simp]
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hi' (by linarith)
    _ = (harmonic J : ℝ) := by simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
    _ ≤ _ := harmonic_le_one_add_log J

def bigL (u : ℝ) : ℝ := 1+|Real.log u|

def tau (u : ℝ) : ℝ := u/(bigL u)^2

theorem L_pos (u : ℝ) : 0 < bigL u := by unfold bigL; positivity

theorem tau_pos {u : ℝ} (hu : 0 < u) : 0 < tau u := by
  unfold tau
  exact div_pos hu (pow_pos (L_pos u) _)

theorem superpoly_tail {c M : ℝ} (hc : 0 < c) (hM : 0 ≤ M) :
    ∃ C ≥ 0, ∀ u : ℝ, 0 < u → u ≤ 1 → Real.exp (-c*u/tau u) ≤ C*u^M := by
  refine ⟨Real.exp (M^2/(4*c)),Real.exp_nonneg _,fun u hu hu' => ?_⟩
  rw [Real.rpow_def_of_pos hu,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hL := L_pos u
  have hl : Real.log u ≤ 0 := Real.log_nonpos hu.le hu'
  have he : u/tau u = (bigL u)^2 := by
    unfold tau
    field_simp [hu.ne',hL.ne']
  rw [show -c*u/tau u = -c*(u/tau u) by ring,he,bigL,abs_of_nonpos hl]
  have hs : 0 ≤ (2*c*(-Real.log u)-M)^2 := sq_nonneg _
  have hn : 0 ≤ c*(-Real.log u) := mul_nonneg hc.le (neg_nonneg.mpr hl)
  have hc' : 0 < 4*c := by positivity
  have h : -c*(1-Real.log u)^2-M*Real.log u ≤ M^2/(4*c) := by
    apply (le_div_iff₀ hc').mpr
    nlinarith [hs,mul_nonneg hc.le hn, sq_nonneg c]
  linarith only [h]

end Unified.DotTakeover.Occupation
#print axioms Unified.DotTakeover.Occupation.lag_weight
#print axioms Unified.DotTakeover.Occupation.superpoly_tail

