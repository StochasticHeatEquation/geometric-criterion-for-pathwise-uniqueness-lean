import Unified.Local17.LocalSurvival

/-! The same survival split bounds all three drift weights near zero.
The constants below are uniform in the power u. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped Topology ENNReal NNReal

noncomputable section
namespace Unified.Local17.Physical

theorem scaled_power {d x u : ℝ} (hd : 0 < d) (hx : 0 ≤ x) (hu : u ∈ Icc (0:ℝ) (1/2)) :
    x ^ u ≤ d ^ u * (1+x/d) ^ (1/2:ℝ) := by
  rw [← div_le_iff₀' (by positivity : 0 < d^u),← Real.div_rpow hx hd.le]
  have h := div_nonneg hx hd.le
  exact (Real.rpow_le_rpow h (le_add_of_nonneg_left zero_le_one) hu.1).trans
    (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right h) hu.2)

theorem small_powers {Ω : Type*} [MeasurableSpace Ω] {p : Measure Ω} [IsProbabilityMeasure p]
    {A X : Ω → ℝ} {d u B C η : ℝ} {G : Set Ω}
    (hd : 0 < d) (he : 0 < η) (ia : Integrable A p)
    (hu : u ∈ Icc (1/8:ℝ) (3/8)) (ix : Integrable X p) (nx : ∀ ω, 0 ≤ X ω)
    (ex : (∫ ω, X ω ∂p) ≤ B * d) (mg : MeasurableSet G)
    (ey : (∫ ω in G, X ω ∂p) ≤ η^8 * d) (bad : p.real Gᶜ ≤ C * d)
    (bd : ∀ ω, A ω ≤ X ω ^ u) :
    (∫ ω, A ω ∂p) ≤ (η*(1+B+2) + 2*(1+B+1+C)*d^(1/8:ℝ)) * d^u := by
  let L := fun ω => 1+X ω/d
  have i : Integrable L p := (integrable_const _).add (ix.div_const _)
  have l : (∫ ω, L ω ∂p) ≤ (1+B)*1 := by
    unfold L
    rw [integral_add (integrable_const _) (ix.div_const _),integral_const,probReal_univ,
      one_smul,integral_div,mul_one]
    exact add_le_add le_rfl ((div_le_iff₀ hd).mpr ex)
  have fine (ω) : A ω ≤ d^(u-1/8) * (L ω ^ (1/2:ℝ) * X ω ^ (1/8:ℝ)) := by
    refine (bd ω).trans ?_
    rw [← mul_assoc]
    by_cases h : X ω = 0
    · rw [h,Real.zero_rpow (by linarith [hu.1] : u ≠ 0),
        Real.zero_rpow (by norm_num : (1/8:ℝ) ≠ 0),mul_zero]
    have xp := lt_of_le_of_ne (nx ω) (Ne.symm h)
    have e : X ω ^ u = X ω ^ (u-1/8) * X ω ^ (1/8:ℝ) := by
      rw [← Real.rpow_add xp,sub_add_cancel]
    rw [e]
    exact mul_le_mul_of_nonneg_right (scaled_power hd (nx ω)
      ⟨by linarith [hu.1],by linarith [hu.2]⟩) (by positivity)
  have crude (ω) : A ω ≤ 2*d^u * L ω ^ (1/2:ℝ) := by
    rw [mul_assoc]
    have up : u ∈ Icc (0:ℝ) (1/2) := ⟨by linarith [hu.1],by linarith [hu.2]⟩
    exact ((bd ω).trans (scaled_power hd (nx ω) up)).trans
      (le_mul_of_one_le_left (by have := nx ω; positivity) (by norm_num))
  have q := split_eighth zero_lt_one hd he (by positivity) (by positivity) i ix ia
    (fun ω => by unfold L; have := nx ω; positivity) nx l mg ey bad fine crude
  rw [Real.one_rpow,one_mul,add_mul,mul_assoc,← Real.rpow_add hd,sub_add_cancel] at q
  exact q.trans_eq (by ring)

end Unified.Local17.Physical

#check Unified.Local17.Physical.scaled_power
#print axioms Unified.Local17.Physical.scaled_power
#check Unified.Local17.Physical.small_powers
#print axioms Unified.Local17.Physical.small_powers
