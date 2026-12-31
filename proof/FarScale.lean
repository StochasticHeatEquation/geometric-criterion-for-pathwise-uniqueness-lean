import DisjointProducts06
open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
namespace FarPair

theorem small_mesh {a H q δ h R : ℝ}
    (ha : 0 < a) (hah : a < H) (hq : 0 < q) (hh : 0 < h)
    (hδ : 0 < δ) (hsmall : h^(1-a/H) ≤ δ)
    (hfar : (h^a)^(1/(q*H)) ≤ R) :
    h ≤ δ * R^q := by
  have hH : 0 < H := ha.trans hah
  have hpow := Real.rpow_le_rpow (by positivity) hfar hq.le
  rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul hh.le,
    show a * (1 / (q*H) * q) = a/H by field_simp] at hpow
  calc
    h = h^(1-a/H) * h^(a/H) := by
      rw [← Real.rpow_add hh, sub_add_cancel, Real.rpow_one]
    _ ≤ δ * R^q := mul_le_mul hsmall hpow (by positivity) hδ.le

theorem unscale {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {be bf wf ie jf D : Ω → ℝ≥0∞} {A B C : ℝ≥0∞}
    (hp : A * B ≠ 0) (hf : A * B ≠ ∞) (hc : C ≠ ∞)
    (h : (∫⁻ x, be x * bf x * (A * ie x * (B * jf x)) ∂P) ≤
      ∫⁻ x, C * (be x * wf x) * D x ∂P) :
    (∫⁻ x, be x * bf x * ie x * jf x ∂P) ≤
      (A*B)⁻¹ * C * ∫⁻ x, be x * wf x * D x ∂P := by
  have hh : A * B * (∫⁻ x, be x * bf x * ie x * jf x ∂P) ≤
      C * ∫⁻ x, be x * wf x * D x ∂P := by
    rw [← lintegral_const_mul' _ _ hf, ← lintegral_const_mul' _ _ hc]
    refine le_trans (le_of_eq (lintegral_congr ?_)) (h.trans_eq (lintegral_congr ?_))
    · intro x
      ac_rfl
    · intro x
      ac_rfl
  have h' := mul_le_mul_right hh (A*B)⁻¹
  rwa [← mul_assoc, ENNReal.inv_mul_cancel hp hf, one_mul, ← mul_assoc] at h'

#print axioms small_mesh
#print axioms unscale
end FarPair
