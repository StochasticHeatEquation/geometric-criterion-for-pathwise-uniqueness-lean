import Unified.RegularCoupling

/-! Uniform value and difference costs after absorption. The remainder is
integrated only against the early-time bound for the weight. -/
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Regular
open Clock Mild

private theorem weighted_bound {D : ℝ≥0} {A E K : ℝ≥0∞}
    {G R W : ℝ × ℝ → ℝ≥0∞} (hA : A < ∞) (hr : Measurable R)
    (hi : (∫⁻ z, R z) ≤ A) (hg : ∀ z, G z ≤ A + R z)
    (hl : ∀ᵐ z ∂volume, (D:ℝ)/2 ≤ z.1 → z.1 ≤ (D:ℝ) → G z ≤ A)
    (he : ∀ p : ℝ × ℝ, p.1 ∈ Ioc (0:ℝ) (D:ℝ) → p.1 ≤ (D:ℝ)/2 → W p ≤ E)
    (hw : (∫⁻ p, W p ∂spaceTime D) ≤ K) :
    (∫⁻ p, W p * G p ∂spaceTime D) ≤ E*A + A*K := by
  have hR : (∫⁻ p, R p ∂spaceTime D) ≤ A := by
    rw [Conv.spaceTime_eq]
    exact (setLIntegral_le_lintegral _ _).trans hi
  refine le_trans (b:=∫⁻ p, E*R p + A*W p ∂spaceTime D) (lintegral_mono_ae ?_) ?_
  · rw [Conv.spaceTime_eq]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst),
      ae_restrict_of_ae hl] with p hp hp'
    rw [mul_comm]
    rcases le_total p.1 ((D:ℝ)/2) with hs|hs
    · refine (mul_le_mul_left (hg p) _).trans ?_
      rw [add_mul,add_comm,mul_comm (R p)]
      exact add_le_add_left (mul_le_mul_left (he p hp hs) _) _
    exact le_add_left (mul_le_mul_left (hp' hs hp.2) _)
  rw [lintegral_add_left (show Measurable (fun p => E*R p) from measurable_const.mul hr),
    lintegral_const_mul _ hr,lintegral_const_mul' _ _ hA.ne]
  exact add_le_add (mul_le_mul_right hR _) (mul_le_mul_right hw _)

theorem holder_costs {D : ℝ≥0} (hD : 0 < D) {a H : ℝ} (ha : 1 < a) (ha2 : a ≤ 2)
    (hH : 0 < H) (hH' : H < min 1 ((3-a)/a)) {A : ℝ≥0∞} (hA : A < ∞) :
    ∃ Z : ℝ≥0∞, Z < ∞ ∧ ∀ (G R : ℝ × ℝ → ℝ≥0∞), Measurable G → Measurable R →
      (∫⁻ z, R z) ≤ A → (∀ z, G z ≤ A + R z) →
      (∀ᵐ z ∂volume, (D:ℝ)/2 ≤ z.1 → z.1 ≤ (D:ℝ) → G z ≤ A) →
      (∀ ε ∈ Ioc (0:ℝ) 1, ∀ x, (∫⁻ p, smoothWeight D a ε x p * G p ∂spaceTime D) ≤ Z) ∧
      (∀ x z ε : ℝ, |x-z| ∈ Ioc (0:ℝ) 1 → ε ∈ Ioc (0:ℝ) 1 →
        (∫⁻ p, deltaWeight D a H x z ε p * G p ∂spaceTime D) ≤ Z) := by
  have hd := NNReal.coe_pos.mpr hD
  have ha0 := (zero_lt_one.trans ha).le
  obtain ⟨C,hC,hb⟩ := heat_lip (half_pos hd) (show (D:ℝ)/2 ≤ (D:ℝ)+1 by linarith)
  obtain ⟨K,hK,hk⟩ := delta_mass hD ha hH hH'
  obtain ⟨J,hJ,hj⟩ := smooth_mass D ha.le ha2
  let E := ENNReal.ofReal C ^ a
  let B := ENNReal.ofReal (Real.sqrt ((D:ℝ)/2))⁻¹ ^ a
  have hE : E < ∞ := ENNReal.rpow_lt_top_of_nonneg ha0 ENNReal.ofReal_ne_top
  have hB : B < ∞ := ENNReal.rpow_lt_top_of_nonneg ha0 ENNReal.ofReal_ne_top
  refine ⟨max (B*A + A*J) (E*A + A*K), max_lt (by finiteness) (by finiteness),?_⟩
  intro G R _ hr hi hg hl
  constructor
  · intro ε hε x
    refine le_trans (weighted_bound hA hr hi hg hl ?_ (hj D le_rfl ε hε x)) (le_max_left _ _)
    intro p hp hs
    have ht : p.1.toNNReal ∈ Ioc 0 D :=
      ⟨Real.toNNReal_pos.mpr hp.1,Real.toNNReal_le_iff_le_coe.mpr hp.2⟩
    simp only [smoothWeight,onTime,indicator_of_mem ht,MildKernel.φ,
      Real.coe_toNNReal _ hp.1.le,div_one,abs_of_nonneg (heatKernel_nonneg _ _)]
    exact kernel_le (p:=((D:ℝ)+ε-p.1,x-p.2)) (half_pos hd) ha0
      (show (D:ℝ)/2 ≤ (D:ℝ)+ε-p.1 by linarith [hε.1])
  · intro x z ε hx hε
    refine le_trans (weighted_bound hA hr hi hg hl ?_
      (show (∫⁻ p, deltaWeight D a H x z ε p ∂spaceTime D) ≤ K from hk _ _ _ hx.1 hε))
      (le_max_right _ _)
    exact fun _ hp hs => early hC hb ha0 (hH'.le.trans (min_le_left _ _)) hx hε hp hs

end Unified.Regular
