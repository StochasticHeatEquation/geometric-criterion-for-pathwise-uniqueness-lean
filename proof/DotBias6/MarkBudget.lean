import Unified.BridgeScale
import Unified.Local16.MassChange

/-! A single marked cost for the unbounded tilt. The split is made at
x = z‖f‖/l = 1. The second variable b is zR, with no upper bound. -/
open MeasureTheory Set Real Unified.Stable Unified.BridgeScale
open scoped ENNReal
noncomputable section
namespace DotBias6

def fee (x b : ℝ) := (x+b) * min x 1

theorem fee_small {x b : ℝ} (hx : 0 ≤ x) (hb : 0 ≤ b) (hs : x ≤ 1) :
    (1+b) * x^2 ≤ fee x b ∧ b*x ≤ fee x b := by
  rw [fee,min_eq_left hs]
  constructor
  · nlinarith [mul_nonneg hb (mul_nonneg hx (sub_nonneg.mpr hs))]
  · nlinarith [sq_nonneg x]

theorem fee_large {x b : ℝ} (hb : 0 ≤ b) (hl : 1 ≤ x) :
    1+b ≤ fee x b ∧ x ≤ fee x b := by
  rw [fee,min_eq_right hl,mul_one]
  exact ⟨add_le_add_left hl _,le_add_of_nonneg_right hb⟩

/-- The division at x = 0 is harmless because the test vanishes identically. -/
theorem fee_factor {x r z : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r) (hz : 0 ≤ z) :
    ENNReal.ofReal (fee (x*z) (r*z)) =
      ENNReal.ofReal (1 + r/x) * cost (x*z) := by
  rcases hx.eq_or_lt with e|h
  · subst x
    simp [fee,cost]
  have hu : 0 ≤ x*z := mul_nonneg h.le hz
  have hp : 0 ≤ 1+r/x := by positivity
  have he : fee (x*z) (r*z) = (1+r/x) * min ((x*z)^2) (x*z) := by
    rw [fee,show x*z+r*z = (1+r/x)*(x*z) by field_simp <;> ring,mul_assoc,
      mul_min_of_nonneg _ _ hu,mul_one,sq]
  rw [he,ENNReal.ofReal_mul hp,cost,Real.eNorm_eq_ofReal_abs,abs_of_nonneg hu,
    ENNReal.ofReal_min,ENNReal.ofReal_pow hu]

theorem marked_fee (a : Index) {x r : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r) :
    (∫⁻ z, ENNReal.ofReal (fee (x * max z 0) (r * max z 0)) ∂marks a) =
    C a * (ENNReal.ofReal x ^ a.val +
      ENNReal.ofReal x ^ (a.val-1) * ENNReal.ofReal r) := by
  have ha := zero_lt_one.trans a.property.1
  have hp := sub_pos.mpr a.property.1
  simp_rw [fun z : ℝ => fee_factor hx hr (le_max_right z 0)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,cost_scale,
    Real.eNorm_eq_ofReal_abs,abs_of_nonneg hx,mul_left_comm]
  congr 1
  rw [ENNReal.ofReal_rpow_of_nonneg hx ha.le,ENNReal.ofReal_rpow_of_nonneg hx hp.le,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hx _),
    ← ENNReal.ofReal_add (Real.rpow_nonneg hx _) (mul_nonneg (Real.rpow_nonneg hx _) hr),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 + r/x)]
  congr 1
  rcases hx.eq_or_lt with e|h
  · subst x
    simp [Real.zero_rpow ha.ne',Real.zero_rpow hp.ne']
  have he : x ^ a.val = x ^ (a.val-1) * x := by
    rw [← Real.rpow_add_one h.ne',sub_add_cancel]
  rw [he]
  field_simp <;> ring

def tailSize (α : ℝ) (B A : ℝ≥0∞) :=
  B + B ^ ((α-1)/α) * A ^ (1/α)

theorem clock_mixed {S : Type*} [MeasurableSpace S] {μ : Measure S} {α : ℝ}
    (ha : 1 < α) {U R : S → ℝ≥0∞} (hu : Measurable U) (hr : Measurable R)
    {B A : ℝ≥0∞} (hB : (∫⁻ s, U s ^ α ∂μ) ≤ B)
    (hA : (∫⁻ s, R s ^ α ∂μ) ≤ A) :
    (∫⁻ s, U s ^ (α-1) * R s ∂μ) ≤ B ^ ((α-1)/α) * A ^ (1/α) := by
  have hp := sub_pos.mpr ha
  have ha' := zero_lt_one.trans ha
  have hcon : Real.HolderConjugate (α/(α-1)) α :=
    Real.holderConjugate_iff.mpr ⟨(one_lt_div hp).mpr (by linarith),by field_simp; ring⟩
  refine (ENNReal.lintegral_mul_le_Lp_mul_Lq μ hcon
    (hu.pow_const (α-1)).aemeasurable hr.aemeasurable).trans ?_
  simp_rw [← ENNReal.rpow_mul,show (α-1)*(α/(α-1)) = α by field_simp,
    show 1/(α/(α-1)) = (α-1)/α by field_simp]
  exact mul_le_mul' (ENNReal.rpow_le_rpow hB (by positivity))
    (ENNReal.rpow_le_rpow hA (by positivity))

theorem total_fee {S : Type*} [MeasurableSpace S] {μ : Measure S} (a : Index)
    {x r : S → ℝ} (hx : Measurable x) (hr : Measurable r)
    (hx0 : ∀ s, 0 ≤ x s) (hr0 : ∀ s, 0 ≤ r s)
    {B A : ℝ≥0∞} (hB : (∫⁻ s, ENNReal.ofReal (x s) ^ a.val ∂μ) ≤ B)
    (hA : (∫⁻ s, ENNReal.ofReal (r s) ^ a.val ∂μ) ≤ A) :
    (∫⁻ s, ∫⁻ z, ENNReal.ofReal (fee (x s * max z 0) (r s * max z 0)) ∂marks a ∂μ)
      ≤ C a * tailSize a.val B A := by
  simp_rw [fun s => marked_fee a (hx0 s) (hr0 s)]
  rw [lintegral_const_mul' _ _ (C_lt_top a).ne,
    lintegral_add_left (hx.ennreal_ofReal.pow_const a.val)]
  exact mul_le_mul_right (add_le_add hB
    (clock_mixed a.property.1 hx.ennreal_ofReal hr.ennreal_ofReal hB hA)) _


theorem tail_scaling {α : ℝ} (ha : 1 < α) (B A l : ℝ≥0∞) :
    tailSize α (B / l ^ α) A =
      l ^ (-α) * B + l ^ (-(α-1)) * B ^ ((α-1)/α) * A ^ (1/α) := by
  have h := zero_lt_one.trans ha
  rw [tailSize,ENNReal.div_rpow_of_nonneg _ _ (div_nonneg (sub_nonneg.mpr ha.le) h.le),← ENNReal.rpow_mul,
    show α*((α-1)/α) = α-1 by field_simp,ENNReal.rpow_neg,ENNReal.rpow_neg,
    div_eq_mul_inv,div_eq_mul_inv,
    mul_comm B, mul_comm (B ^ ((α-1)/α))]

theorem scaled_fee {S : Type*} [MeasurableSpace S] {μ : Measure S} (a : Index)
    {x r : S → ℝ} (hx : Measurable x) (hr : Measurable r)
    (hx0 : ∀ s, 0 ≤ x s) (hr0 : ∀ s, 0 ≤ r s)
    {B A : ℝ≥0∞} (hB : (∫⁻ s, ENNReal.ofReal (x s) ^ a.val ∂μ) ≤ B)
    (hA : (∫⁻ s, ENNReal.ofReal (r s) ^ a.val ∂μ) ≤ A)
    {l : ℝ} (hl : 0 < l) :
    (∫⁻ s, ∫⁻ z, ENNReal.ofReal
      (fee (x s / l * max z 0) (r s * max z 0)) ∂marks a ∂μ) ≤
    C a * tailSize a.val (B / ENNReal.ofReal l ^ a.val) A := by
  apply total_fee a (hx.div_const l) hr (fun s => div_nonneg (hx0 s) hl.le) hr0 _ hA
  have ha := zero_lt_one.trans a.property.1
  have ht := ENNReal.inv_ne_top.mpr
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hl a.val)).ne'
  simp_rw [ENNReal.ofReal_div_of_pos hl,ENNReal.div_rpow_of_nonneg _ _ ha.le,
    ENNReal.ofReal_rpow_of_nonneg hl.le ha.le,div_eq_mul_inv]
  rw [lintegral_mul_const' _ _ ht]
  exact mul_le_mul_left hB _

#print axioms tail_scaling
#print axioms scaled_fee
#check @total_fee
#print axioms fee_small
#print axioms fee_large
#print axioms marked_fee
#print axioms clock_mixed
#print axioms total_fee
end DotBias6
