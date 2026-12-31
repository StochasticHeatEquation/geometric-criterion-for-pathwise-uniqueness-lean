import FarReal
import FarWindow
import FarShared

open MeasureTheory Filter Set Group06.Disjoint
open scoped ENNReal NNReal
noncomputable section
namespace FarPair
universe u

theorem far_rectangle_pair {q H a K C c : ℝ}
    (hq : 2 < q) (ha : 0 < a) (haH : a < H)
    (hk : 0 < K) (hC : 0 < C) (hc : 0 < c) :
    ∃ D h₀ : ℝ, 0 < D ∧ 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ →
      ∀ {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
        (e f : Label P F q H a K C c h), e.t ≤ f.t → Shared e f →
        (h^a)^(1/(q*H)) < dist e f →
        (∫ z, e.b z * f.b z * e.I z * f.I z ∂P) ≤
          D * (R e f)^(-(q*H)) * ∫ z, e.b z * f.w z * e.M 2 z ∂P := by
  have hH : 0 < H := ha.trans haH
  have hq0 : 0 < q := by linarith
  obtain ⟨δ,hd,hd',hk'⟩ := choose_delta hq0 hk
  have hex : 0 < 1-a/H := sub_pos.mpr ((div_lt_one hH).mpr haH)
  let B := c * ((1:ℝ)/2)^H
  have hb : 0 < B := by unfold B; positivity
  refine ⟨(c*δ^H*B)⁻¹*C,min 1 (δ^((1-a/H)⁻¹)),by positivity,by positivity,?_⟩
  intro h hh hh0 Ω m P p F fc fr e f ht hs hdistance
  have hsmall := Real.rpow_le_rpow hh.le (le_min_iff.mp hh0).2 hex.le
  rw [Real.rpow_inv_rpow hd.le hex.ne'] at hsmall
  have hfar : (h^a)^(1/(q*H)) ≤ R e f :=
    le_min (Real.rpow_le_one (by positivity)
      (Real.rpow_le_one hh.le (le_min_iff.mp hh0).1 ha.le) (by positivity)) hdistance.le
  have hr : 0 < R e f := lt_of_lt_of_le (by positivity) hfar
  obtain ⟨v,hv,hle,hdis⟩ := window e f ht hq hk hh hd hd' hk' hr
    (small_mesh ha haH hq0 hh hd hsmall hfar)
  have hp := common e f ht hv hs hdis
  have he := mul_le_mul_of_nonneg_left (lower_scale hH.le hd hr hle) hc.le
  have hf : B ≤ c * (h + 2 - f.t)^H :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by norm_num) (by linarith [f.tx.2.1]) hH.le) hc.le
  have hcost := pair_cost e f hh hC.le ht hv hp (by positivity) hb he hf
  have eq : (c * (δ ^ H * R e f ^ (q * H)) * B)⁻¹ * C =
      (c * δ ^ H * B)⁻¹ * C * R e f ^ (-(q*H)) := by
    rw [Real.rpow_neg hr.le]
    simp only [mul_inv_rev]
    ring
  rw [eq] at hcost
  exact real_cost e f hh (by positivity) hcost

#check far_rectangle_pair
#print axioms far_rectangle_pair
end FarPair
