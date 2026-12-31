import Unified.TailInterface

noncomputable section
open MeasureTheory Set Filter TopologicalSpace SheTheorem
open scoped NNReal ENNReal
namespace Unified.Theory15.UnitNoise14
open Unified.Tail

variable {Ω E ι : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} [NormedAddCommGroup E] {T : ℝ≥0} {a : ℝ}
    {K : ℝ≥0 → Ω → ℝ → E} {H : ℝ≥0 → Ω → ℝ → ℝ}
    {M : ℝ≥0 → Ω → E} {C J : ℝ≥0∞}

def Dom (T : ℝ≥0) (C : ℝ≥0∞) (K : ℝ≥0 → Ω → ℝ → E)
    (H : ℝ≥0 → Ω → ℝ → ℝ) :=
  ∀ v : ℝ≥0, 0 < v → v ≤ T → ∀ ω y, ‖K v ω y‖ₑ ≤ C * ‖H v ω y‖ₑ

theorem root (ha : 0 < a) (hc : C ≠ ∞) (dom : Dom T C K H) (ω : Ω) :
    clock a 0 T K ω ^ (1/a:ℝ) ≤ C * clock a 0 T H ω ^ (1/a:ℝ) := by
  have hd : C^a ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg ha.le hc
  have h : clock a 0 T K ω ≤ C^a * clock a 0 T H ω := by
    unfold clock
    rw [← lintegral_const_mul' _ _ hd]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    rw [← lintegral_const_mul' _ _ hd]
    apply lintegral_mono
    intro y
    change ‖K v.toNNReal ω y‖ₑ ^ a ≤ C ^ a * ‖H v.toNNReal ω y‖ₑ ^ a
    rw [← ENNReal.mul_rpow_of_nonneg _ _ ha.le]
    exact ENNReal.rpow_le_rpow (dom _ (Real.toNNReal_pos.mpr hv.1)
      (Real.toNNReal_le_iff_le_coe.mpr hv.2) ω y) ha.le
  refine (ENNReal.rpow_le_rpow h (by positivity : (0:ℝ) ≤ 1/a)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← ENNReal.rpow_mul,mul_one_div_cancel ha.ne',ENNReal.rpow_one]

theorem finite (ha : 0 < a) (hc : C ≠ ∞) (dom : Dom T C K H)
    (hs : Pred F H)
    (hfin : (∫⁻ ω, clock a 0 T H ω ^ (1/a:ℝ) ∂P) ≠ ∞) :
    ∀ᵐ ω ∂P, clock a 0 T K ω ≠ ∞ := by
  filter_upwards [ae_lt_top ((hs.clock a 0 T).pow_const (1/a:ℝ)) hfin] with ω hw he
  have h := root ha hc dom ω
  rw [he,ENNReal.top_rpow_of_pos (by positivity)] at h
  exact ENNReal.mul_ne_top hc hw.ne (top_unique h)

theorem terminal {G : Set Ω} (ha : 0 < a) (hc : C ≠ ∞) (dom : Dom T C K H)
    (hz : ∀ᵐ ω ∂P, M 0 ω = 0)
    (test : (∫⁻ ω in G, maximum 0 T M ω ^ (1:ℝ) ∂P) ≤
      J * ∫⁻ ω in G, clock a 0 T K ω ^ (1/a:ℝ) ∂P) :
    (∫⁻ ω in G, ‖M T ω‖ₑ ∂P) ≤
      (J*C) * ∫⁻ ω in G, clock a 0 T H ω ^ (1/a:ℝ) ∂P := by
  rw [mul_assoc,← lintegral_const_mul' _ _ hc]
  refine le_trans ?_ (test.trans (mul_le_mul_right (lintegral_mono (root ha hc dom)) _))
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_of_ae hz] with ω hw
  rw [ENNReal.rpow_one]
  exact le_iSup₂_of_le (T:ℝ) (show (T:ℝ) ∈ Icc ((0:ℝ≥0):ℝ) T from
    ⟨NNReal.coe_nonneg _,le_rfl⟩) (by simp [hw])

end Unified.Theory15.UnitNoise14

#check @Unified.Theory15.UnitNoise14.root
#print axioms Unified.Theory15.UnitNoise14.root
#print axioms Unified.Theory15.UnitNoise14.terminal
