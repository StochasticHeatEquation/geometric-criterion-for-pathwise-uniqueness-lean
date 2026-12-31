import DisjointProducts06

open MeasureTheory Set Filter
noncomputable section
namespace FarPair

theorem radius {K δ q R u : ℝ} (hk : 0 ≤ K) (hd : 0 < δ)
    (hq : 0 < q) (hr : 0 < R) (hu : 0 ≤ u) (hub : u ≤ 3 * δ * R^q)
    (hc : 2 * K * (3 * δ)^(1/q) ≤ 1) :
    K * u^(1/q) ≤ R / 2 := by
  have h := Real.rpow_le_rpow hu hub (by positivity : (0 : ℝ) ≤ 1/q)
  rw [Real.mul_rpow (by positivity) (by positivity), one_div,
    Real.rpow_rpow_inv hr.le hq.ne'] at h
  rw [one_div] at hc ⊢
  nlinarith [mul_le_mul_of_nonneg_left h hk, mul_le_mul_of_nonneg_right hc hr.le]

theorem choose_delta {q K : ℝ} (hq : 0 < q) (hk : 0 < K) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ 2 * K * (3 * δ)^(1/q) ≤ 1 := by
  let d := ((2*K)⁻¹)^q / 3
  have hd : 0 < d := by unfold d; positivity
  refine ⟨min d (1/2), lt_min hd (by norm_num), min_le_right _ _, ?_⟩
  have h : 3 * min d (1/2) ≤ ((2*K)⁻¹)^q := by
    have a := min_le_left d ((1:ℝ)/2)
    unfold d at a
    linarith
  have a := Real.rpow_le_rpow (by positivity) h (by positivity : (0:ℝ) ≤ 1/q)
  rw [one_div q, Real.rpow_rpow_inv (by positivity) hq.ne'] at a
  rw [one_div q]
  exact (mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ 2*K)).trans_eq
    (mul_inv_cancel₀ (by positivity))

theorem lower_scale {q H δ R u : ℝ} (hH : 0 ≤ H)
    (hd : 0 < δ) (hr : 0 < R) (hu : δ * R^q ≤ u) :
    δ^H * R^(q*H) ≤ u^H := by
  rw [Real.rpow_mul hr.le, ← Real.mul_rpow hd.le (Real.rpow_nonneg hr.le q)]
  exact Real.rpow_le_rpow (by positivity) hu hH

-- This uses the ambient driver measure, so exceptional support sets
-- need not be uniform in the sample, space or time coordinate.
theorem ae_product_zero {Ξ : Type*} [MeasurableSpace Ξ] (ν : Measure Ξ)
    (J : Ξ → Prop) (p f g : Ξ → ℝ) (U V : Ξ → Set ℝ)
    (hd : ∀ z, J z → Disjoint (U z) (V z))
    (hf : ∀ᵐ z ∂ν, J z → p z ∉ U z → f z = 0)
    (hg : ∀ᵐ z ∂ν, J z → p z ∉ V z → g z = 0) :
    ∀ᵐ z ∂ν, J z → f z * g z = 0 := by
  filter_upwards [hf, hg] with z a b
  intro hj
  by_cases h : p z ∈ U z
  · rw [b hj (Set.disjoint_left.mp (hd z hj) h), mul_zero]
  · rw [a hj h, zero_mul]

#print axioms radius
#print axioms choose_delta
#print axioms lower_scale
#print axioms ae_product_zero
end FarPair
