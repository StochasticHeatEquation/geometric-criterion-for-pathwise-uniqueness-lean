import Unified.Theory07.Tangent
import Mathlib.Analysis.MeanInequalities

open Real Set
noncomputable section
namespace Unified.Theory07
variable {β p q y z τ u a : ℝ}

def loss (τ z : ℝ) := 1 - (cut τ z)^2

theorem loss_range (ht : 0 < τ) (hz : 0 ≤ z) : loss τ z ∈ Icc (0:ℝ) 1 := by
  obtain ⟨h₁,h₂⟩ := cut_range ht hz
  unfold loss
  constructor <;> nlinarith [sq_nonneg (cut τ z)]

theorem slope_offset (hp : 0 ≤ p) (hy : y ∈ Ioo (0:ℝ) 1) (hu : 0 < u) :
    0 ≤ linOffset p y u := by
  have ht : 0 < height p y := rpow_pos_of_pos (baseP_pos ⟨hy.1,hy.2.le⟩) _
  have h2 : 0 < 2-y := by linarith [hy.2]
  have h1 : 0 < 1-y := sub_pos.mpr hy.2
  unfold linOffset linSlope
  apply mul_nonneg _ hu.le
  nlinarith [mul_nonneg ht.le (show 0 ≤ 2*p*(1-y)/(2-y) by positivity)]

theorem perturb_supporting_line (hβ : 0 ≤ β) (hbp : β ≤ p)
    (ht : 0 < τ) (hu : 0 < u) (hy : τ*u < 1) (hs : linSlope p (τ*u) ≤ 1)
    (hz : 0 ≤ z) :
    linSlope p (τ*u)*z-linOffset p (τ*u) u ≤ z * (loss τ z)^β := by
  have hp := hβ.trans hbp
  have hy' : τ*u ∈ Ioo (0:ℝ) 1 := ⟨mul_pos ht hu,hy⟩
  have hb := loss_range ht hz
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_ge' hb.1 hb.2 hβ hbp) hz)
  rcases hp.eq_or_lt with he|hp'
  · rw [← he]
    simp [linOffset,linSlope,height]
  have ho := slope_offset hp hy' hu
  rcases hz.eq_or_lt with he|hz'
  · rw [← he,mul_zero,zero_mul]
    linarith
  rcases le_total (τ*z) 1 with ht'|ht'
  · have he : loss τ z = baseP (τ*z) := by
      rw [loss,cut,max_eq_left (sub_nonneg.mpr ht'),baseP]
      ring
    rw [he]
    apply le_of_mul_le_mul_left _ ht
    unfold linOffset
    have h := ratio_support hp' hy' hs (x := τ*z) ⟨mul_pos ht hz',ht'⟩
    unfold linOffset at h
    linarith
  · rw [loss,cut,max_eq_right (sub_nonpos.mpr ht'),zero_pow (by decide : 2 ≠ 0),
        sub_zero,one_rpow,mul_one]
    exact (sub_le_self _ ho).trans (mul_le_of_le_one_left hz hs)

/-- The endpoint value of Y(a,1/p), including the infinite exponent. -/
def endpointCost (a p : ℝ) :=
  if p = 0 then a else (1/p-1)*(a/(1/p))^((1/p)/(1/p-1))

def Lzero (a q p : ℝ) := max (endpointCost a q) (endpointCost a p)

theorem endpoint_young (ha : 0 ≤ a) (hp : 0 ≤ p) (hp' : p ≤ 1/2) (hz : 0 ≤ z) :
    a*z^p ≤ z + endpointCost a p := by
  rcases hp.eq_or_lt with h|h
  · simp [← h, endpointCost,hz]
  have h1 : 0 < 1-p := by linarith
  have hc := Real.holderConjugate_one_div h h1 (by ring)
  have ht := Real.young_inequality_of_nonneg (rpow_nonneg hz p)
    (show 0 ≤ a/(1/p) by positivity) hc
  rw [← rpow_mul hz, mul_one_div_cancel h.ne', rpow_one] at ht
  have hq : (1/p)/(1/p-1) = 1/(1-p) := by
    have hh : 0 < 1/p-1 := sub_pos.mpr ((lt_div_iff₀ h).mpr (by linarith))
    field_simp
  rw [endpointCost,ite_eq_right h.ne',hq]
  have hm := mul_le_mul_of_nonneg_left ht (show 0 ≤ 1/p by positivity)
  convert hm using 1 <;> field_simp

theorem power_envelope (ha : 0 ≤ a) (hq : 0 ≤ q) (hqb : q ≤ β)
    (hbp : β ≤ p) (hp : p ≤ 1/2) (hz : 0 ≤ z) :
    a*z^β ≤ z + Lzero a q p := by
  rcases le_total z 1 with h|h
  · exact (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_ge' hz h hq hqb) ha).trans
      ((endpoint_young ha hq (hqb.trans (hbp.trans hp)) hz).trans
        (add_le_add_right (le_max_left _ _) _))
  · exact (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le h hbp) ha).trans
      ((endpoint_young ha (hq.trans (hqb.trans hbp)) hp hz).trans
        (add_le_add_right (le_max_right _ _) _))

#print axioms loss_range
#print axioms slope_offset
#print axioms perturb_supporting_line
#print axioms endpoint_young
#print axioms power_envelope
#check power_envelope
end Unified.Theory07
