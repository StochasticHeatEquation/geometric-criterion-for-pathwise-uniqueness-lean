import Unified.Laplace30.CoarseStop

/-! Spatial integrability for the ordinary profile drift. Only the
first and second spatial moments of the density are required. -/
open MeasureTheory ProbabilityTheory Filter Set Real SheTheorem
open Unified.Local16 Unified.Local17.Physical
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Laplace30.Coarse

universe u
set_option maxHeartbeats 900000
local instance : BorelSpace State := Theory15.stateBorel

variable {α γ e K R s : ℝ} {r : Regularization α}

theorem active_power_majorant (ha : 1 < α ∧ α ≤ 2)
    (hg : 1/α ≤ γ ∧ γ < 1) (r : Regularization α) (y : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    (active r.D r.ξ γ y v)^α ≤ v + v^2 := by
  have ha' : 0 < α := zero_lt_one.trans ha.1
  have hg' : 0 < γ := lt_of_lt_of_le (by positivity : 0 < 1/α) hg.1
  have hlo : 1 ≤ γ*α := (div_le_iff₀ ha').mp hg.1
  have hhi : γ*α ≤ 2 := (mul_le_of_le_one_left ha'.le hg.2.le).trans ha.2
  have h : active r.D r.ξ γ y v ≤ v^γ := by
    unfold active
    by_cases hy : y ∈ r.D
    · rw [indicator_of_mem hy,max_eq_left hv]
      exact sub_le_iff_le_add.mpr (Real.rpow_add_le_add_rpow hv r.positive.le hg'.le hg.2.le)
    · rw [indicator_of_notMem hy]
      exact Real.rpow_nonneg hv _
  refine (Real.rpow_le_rpow (active_nn r.D r.positive hg' _ _) h ha'.le).trans ?_
  rw [←Real.rpow_mul hv]
  rcases hv.eq_or_lt with eq | hv'
  · subst v
    simp [Real.zero_rpow (mul_pos hg' ha').ne']
  rcases le_total v 1 with hl | hl
  · refine (Real.rpow_le_rpow_of_exponent_ge hv' hl hlo).trans ?_
    rw [Real.rpow_one]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · refine (Real.rpow_le_rpow_of_exponent_le hl hhi).trans ?_
    rw [Real.rpow_two]
    exact le_add_of_nonneg_left hv

theorem heat_abs_bound (hk : 0 < K) (he : 0 < e) (hs : 0 < s) (R y : ℝ) :
    ‖heat K e R s y‖ ≤ (e/s + 1/(4*s) + 1/(2*s)) * (K*s^(-e)) := by
  let z := square R y / (4*s)
  let M := K*s^(-e)
  have hm : 0 < M := by unfold M; positivity
  have hz : 0 ≤ z := by unfold z square; positivity
  have h₁ : exp (-z) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr hz)
  have h₂ : z * exp (-z) ≤ 1 := by
    rw [exp_neg,←div_eq_mul_inv,div_le_iff₀ (exp_pos _),one_mul]
    linarith [Real.add_one_le_exp z]
  have hside : 0 ≤ side R y ∧ side R y ≤ 1 := by unfold side; split <;> norm_num
  have hc : 0 ≤ side R y / (4*s) := div_nonneg hside.1 (by positivity)
  have hc' : side R y / (4*s) ≤ 1/(4*s) :=
    div_le_div_of_nonneg_right hside.2 (by positivity)
  have hz' : square R y / (8*s^2) = z/(2*s) := by
    unfold z
    field_simp
    ring
  have h3 : ‖-e/s + side R y/(4*s) + square R y/(8*s^2)‖ ≤
      e/s + 1/(4*s) + z/(2*s) := by
    rw [Real.norm_eq_abs,hz',abs_le,neg_div]
    constructor <;> linarith [show 0 ≤ z/(2*s) by positivity, show 0 ≤ e/s by positivity]
  have hp : 0 ≤ e/s + 1/(4*s) := by positivity
  have hh : (e/s + 1/(4*s) + z/(2*s)) * exp (-z) ≤ e/s + 1/(4*s) + 1/(2*s) := by
    rw [add_mul,div_mul_eq_mul_div]
    exact add_le_add (mul_le_of_le_one_right hp h₁)
      (div_le_div_of_nonneg_right h₂ (by positivity))
  rw [heat,norm_mul,Real.norm_of_nonneg (V_pos hk hs).le]
  refine (mul_le_mul_of_nonneg_right h3 (V_pos hk hs).le).trans ?_
  have hv : V K e R s y = M * exp (-z) := by rw [V,neg_div]
  rw [hv,←mul_assoc,mul_right_comm]
  exact mul_le_mul_of_nonneg_right hh hm.le

theorem drift_integrable (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (hK : 0 < K) (he : 0 < e) (hs : 0 < s)
    (r : Regularization α) (R : ℝ) {u : ℝ → ℝ}
    (mu : Measurable u) (hu : ∀ x, 0 ≤ u x)
    (h₁ : Integrable u) (h₂ : Integrable (fun x => u x ^ 2)) :
    Integrable (drift r.D r.ξ α γ K e R s u) := by
  have mv := (profile_test (e := e) (R := R) hK hs).measurable
  have ms : Measurable (side R) :=
    measurable_const.ite (measurableSet_lt measurable_const continuous_abs.measurable) measurable_const
  have mh : Measurable (heat K e R s) := by unfold heat square; fun_prop
  have ma : Measurable (fun y => (active r.D r.ξ γ y (u y))^α) := by
    have eq : (fun y => active r.D r.ξ γ y (u y)) =
        r.D.indicator (fun y => (max (u y) 0 + r.ξ)^γ - r.ξ^γ) := by
      ext y
      by_cases hy : y ∈ r.D <;> simp [active,hy]
    change Measurable (fun y => ((fun z => active r.D r.ξ γ z (u z)) y)^α)
    rw [eq]
    exact (Measurable.indicator (by fun_prop) r.interval.measurableSet).pow_const _
  have hg' : 0 < γ := lt_of_lt_of_le (by have := ha.1; exact one_div_pos.mpr (by linarith)) hg.1
  have hi : Integrable (fun y => (active r.D r.ξ γ y (u y))^α) := by
    refine (h₁.add h₂).mono' ma.aestronglyMeasurable ?_
    filter_upwards with y
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (active_nn r.D r.positive hg' y _) _)]
    exact active_power_majorant ha hg r y (hu y)
  have hv : ∀ᵐ y : ℝ, ‖(V K e R s y)^α‖ ≤ (K*s^(-e))^α := by
    filter_upwards with y
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (V_pos hK hs).le _)]
    exact Real.rpow_le_rpow (V_pos hK hs).le ((profile_test hK hs).bound y)
      (zero_le_one.trans ha.1.le)
  exact (h₁.mul_bdd mh.aestronglyMeasurable (ae_of_all _ (heat_abs_bound hK he hs R))).add
    (hi.mul_bdd (mv.pow_const _).aestronglyMeasurable hv)

end Unified.Laplace30.Coarse
