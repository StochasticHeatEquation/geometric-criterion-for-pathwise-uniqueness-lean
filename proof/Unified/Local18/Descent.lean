import Unified.Local18.LowVolume
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp

/-!
Turn the unit-time bridge descent estimate at a.e. spatial point into
polynomial decay for a zero. The Hölder coefficient needs only a first
moment. The threshold is selected locally uniformly in the starting
measure once the exponents and the descent constant have been fixed.
-/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology

namespace Unified.Local18

theorem exp_power_cut {b p : ℝ} (hb : 0 < b) (hp : 0 < p) (r : ℝ) :
    ∃ L : ℝ, ∀ q : ℝ, L ≤ q → 0 < q → q ^ r * Real.exp (-b * q ^ p) ≤ 1 := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (r / p) b hb).comp
    (tendsto_rpow_atTop hp)
  obtain ⟨L, hl⟩ := eventually_atTop.1 (h.eventually (ge_mem_nhds zero_lt_one))
  refine ⟨L, fun q hq pq => ?_⟩
  have e : (q ^ p) ^ (r / p) * Real.exp (-b * q ^ p) ≤ 1 := hl q hq
  rwa [← Real.rpow_mul pq.le, mul_div_cancel₀ _ hp.ne'] at e

/-- Applies with p = 1 - γ and W = P₁ν(x). -/
theorem descent_cut {c p : ℝ} (hc : 0 < c) (hp : 0 < p) (B : ℝ) :
    ∃ L : ℝ, 64 ≤ L ∧ ∀ Z W : ℝ, L ≤ Z → Real.sqrt Z / 4 ≤ W →
      1 ≤ W / 2 ∧ Real.exp (-c * W ^ p) ≤ 1 / ((1 + Z) ^ B * (1 + Z) ^ 10) := by
  let b := c * (1 / 8 : ℝ) ^ p
  have pb : 0 < b := by unfold b; positivity
  obtain ⟨M, hm⟩ := exp_power_cut pb (by positivity : 0 < p / 2) (B + 10)
  refine ⟨max 64 M, le_max_left _ _, fun Z W hZ hW => ?_⟩
  obtain ⟨z64, zm⟩ := max_le_iff.mp hZ
  have z : 0 ≤ Z := by linarith
  have pq : 0 < 1 + Z := by positivity
  have s : 8 ≤ Real.sqrt Z := Real.le_sqrt_of_sq_le (by linarith)
  have e : Real.sqrt (1 + Z) ≤ 2 * Real.sqrt Z := by
    rw [Real.sqrt_le_iff, mul_pow, Real.sq_sqrt z]
    exact ⟨by positivity, by linarith⟩
  have u : 1 / 8 * Real.sqrt (1 + Z) ≤ W := by linarith
  have d := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) u hp.le) hc.le
  rw [Real.mul_rpow (by norm_num) (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
    ← Real.rpow_mul pq.le, show (1 / 2 : ℝ) * p = p / 2 by ring, ← mul_assoc] at d
  have ha := hm (1 + Z) (by linarith) pq
  rw [Real.rpow_add pq, Real.rpow_ofNat] at ha
  refine ⟨by linarith, (Real.exp_le_exp.mpr
    (show -c * W ^ p ≤ -b * (1 + Z) ^ (p / 2) by unfold b; linarith only [d])).trans ?_⟩
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact ha

theorem scale_balance {q ζ A D : ℝ} (pq : 0 < q) (hz : 0 < ζ) :
    A * q ^ 36 * ((q ^ (46 / ζ))⁻¹) ^ ζ +
      (4 * (D * (1 / (q ^ (46 / ζ) * q ^ 10)))) / (q ^ (46 / ζ))⁻¹ =
        (A + 4 * D) / q ^ 10 := by
  rw [Real.inv_rpow (by positivity), ← Real.rpow_mul pq.le, div_mul_cancel₀ _ hz.ne',
    Real.rpow_ofNat]
  have pb : 0 < q ^ (46 / ζ) := by positivity
  field_simp

/-- The scalar cutoff works on *any* coupling space and for every Z ≥ L.
The low point bound may have an exceptional Lebesgue-null set of x. -/
theorem zero_decay {c p ζ : ℝ} (hc : 0 < c) (hp : 0 < p) (hz : 0 < ζ) :
    ∃ L : ℝ, 64 ≤ L ∧ ∀ Z : ℝ, L ≤ Z →
    ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {E : Set Ω} {f : Ω → ℝ → ℝ} {J : Ω → ℝ} {W : ℝ → ℝ} {A D : ℝ},
      0 ≤ D → MeasurableSet E → Measurable (Function.uncurry f) → Integrable J P →
      (∫ w, J w ∂P) ≤ A * (1 + Z) ^ 36 →
      (∀ᵐ w ∂P, modulusBound ζ (J w) (f w)) →
      (∀ᵐ w ∂P, w ∈ E → ∃ z ∈ Icc (-1 : ℝ) 1, f w z = 0) →
      (∀ x : ℝ, |x| ≤ 2 → Real.sqrt Z / 4 ≤ W x) →
      (∀ᵐ x ∂spatial, P.real {w | f w x < W x / 2} ≤ D * Real.exp (-c * W x ^ p)) →
      P.real E ≤ (A + 4 * D) / (1 + Z) ^ 10 := by
  obtain ⟨L, hl, h⟩ := descent_cut hc hp (46 / ζ)
  refine ⟨L, hl, ?_⟩
  intro Z hZ Ω m P inst E f J W A D hd me mf ij hj hm he hw hpw
  have hq : 1 ≤ 1 + Z := by linarith
  have pq := zero_lt_one.trans_le hq
  have pb := Real.one_le_rpow hq (show 0 ≤ 46 / ζ by positivity)
  have low : ∀ᵐ x ∂spatial, P.real {w | f w x < 1} ≤
      D * (1 / ((1 + Z) ^ (46 / ζ) * (1 + Z) ^ 10)) := by
    filter_upwards [hpw, ae_restrict_mem (μ := volume)
      (measurableSet_Icc (a := (-2 : ℝ)) (b := 2))] with x hx xi
    obtain ⟨a,b⟩ := h Z (W x) hZ (hw x (abs_le.mpr xi))
    have sub : {w | f w x < 1} ⊆ {w | f w x < W x / 2} :=
      fun _ hw' => lt_of_lt_of_le hw' a
    exact (measureReal_mono (μ := P) sub).trans (hx.trans (mul_le_mul_of_nonneg_left b hd))
  have bound := hit_by_low_volume (by positivity : 0 < ((1 + Z) ^ (46 / ζ))⁻¹)
    (inv_le_one_of_one_le₀ pb) hz me mf ij hm he low
  refine bound.trans ((add_le_add (mul_le_mul_of_nonneg_right hj (by positivity :
    0 ≤ (((1 + Z) ^ (46 / ζ))⁻¹) ^ ζ)) le_rfl).trans_eq ?_)
  exact scale_balance pq hz

end Unified.Local18
