import Unified.Local20.SingleVector

/-! The time-discounted norm is equivalent to the ordinary spacetime
square norm. Compact support supplies the original stable clock. -/
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal Topology InnerProductSpace
noncomputable section
namespace Unified.Local20.Single
open Unified.Stable Unified.Local20.Band
open scoped Unified.Conv

open Cap (view)

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {η : ℝ} {H V : ℝ≥0 → Ω → ℝ → ℝ}

theorem density_meas (p : PredictableField F H) (ω : Ω) :
    Measurable (view H ω) := Couple.Lip.slice_meas (show Tail.Pred F H from p) ω

theorem undo (η : ℝ≥0) (P : Measure Ω) (H : ℝ≥0 → Ω → ℝ → ℝ) :
    energy P 0 H ≤ ‖Real.exp η‖ₑ ^ 2 * energy P η H := by
  unfold energy
  rw [← lintegral_const_mul' _ _ (by finiteness)]
  apply lintegral_mono
  intro ω
  dsimp only
  rw [← lintegral_const_mul' _ _ (by finiteness)]
  apply lintegral_mono_ae
  filter_upwards [slab_time_ae] with y hy
  have h : 1 ≤ Real.exp η * w η y := by
    rw [w,← Real.exp_add,Real.one_le_exp_iff]
    nlinarith [η.coe_nonneg,hy.2]
  rw [← mul_pow,eNorm_mul,eNorm_mul]
  simp only [w,neg_zero,zero_mul,Real.exp_zero,eNorm_one,one_mul]
  apply pow_le_pow_left
  rw [← mul_assoc,← eNorm_mul]
  exact le_mul_of_one_le_left' (by
    rw [Real.eNorm_eq_ofReal_abs,ENNReal.one_le_ofReal]
    exact h.trans (le_abs_self _))

theorem plain_fin {η : ℝ≥0} (hf : energy P η H ≠ ∞) : energy P 0 H ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top (by finiteness) hf) (undo η P H)

theorem plain_mem {η : ℝ≥0} (p : PredictableField F H) (hf : energy P η H ≠ ∞) :
    ∀ᵐ ω ∂P, MemLp (view H ω) 2 slab := by
  have hm : Measurable (fun z : Ω × Plane => ‖view H z.1 z.2‖ₑ ^ 2) :=
    (show Tail.Pred F H from p).meas.eNorm.pow_const (2:ℕ)
  have h := plain_fin hf
  simp only [energy,w,neg_zero,zero_mul,Real.exp_zero,one_mul] at h
  filter_upwards [ae_lt_top (show Measurable (fun ω => ∫⁻ y, ‖view H ω y‖ₑ ^ 2 ∂slab) from hm.lintegral_prod_right') h] with ω hw
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
    (density_meas p ω).aestronglyMeasurable]
  simpa only [ENNReal.toReal_ofNat,ENNReal.rpow_ofNat] using hw

theorem plain_integral {η : ℝ≥0} (p : PredictableField F H) (hf : energy P η H ≠ ∞) :
    MemLp (fun ω => (eLpNorm (view H ω) 2 slab).toReal) 2 P := by
  have hm : Measurable (fun z : Ω × Plane => ‖view H z.1 z.2‖ₑ ^ 2) :=
    (show Tail.Pred F H from p).meas.eNorm.pow_const (2:ℕ)
  have he (ω) : eLpNorm (view H ω) 2 slab =
      (∫⁻ y, ‖view H ω y‖ₑ ^ 2 ∂slab) ^ (1/2:ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (density_meas p ω).aestronglyMeasurable]
    simp
  have hh : Measurable (fun ω => (eLpNorm (view H ω) 2 slab).toReal) := by
    simp_rw [he]
    exact (hm.lintegral_prod_right'.pow_const _).ennreal_toReal
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
    hh.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat,ENNReal.rpow_ofNat]
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) (lt_top_iff_ne_top.mpr (plain_fin hf))
  filter_upwards [plain_mem p hf] with ω hw
  simp only [w,neg_zero,zero_mul,Real.exp_zero,one_mul,Real.eNorm_of_nonneg
    ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hw.eLpNorm_lt_top.ne]
  exact (sq_norm hw.aestronglyMeasurable).le

variable {B R : ℝ} {b : Ω → Field}
theorem integrable_input (hb : Coefficient P B b) (hs : Supported P R b)
    (hm : ∀ᵐ ω ∂P, MemLp (view H ω) 2 slab) :
    ∀ᵐ ω ∂P, Integrable (linearInput b (view H) ω) slab := by
  filter_upwards [hb.meas,hb.bound,hs,hm] with ω h1 h2 h3 h4
  exact (compact_mem h1 h2 h3).integrable_mul h4

theorem clock (a : Index) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hb : Coefficient P B b) (hs : Supported P R b)
    (p : PredictableField F H) (hm : ∀ᵐ ω ∂P, MemLp (view H ω) 2 slab) :
    ∀ᵐ ω ∂P, Tail.clock a.val 0 1 (rawDriver (linearInput b (view H))) ω ≠ ∞ := by
  have ha := zero_lt_one.trans a.property.1
  obtain ⟨C,hC,hc⟩ := raw_clock_bound (Ω := Ω) ha
  obtain ⟨E,hE,he⟩ := truncated_input a.property.1 a.property.2.le hB hR
  filter_upwards [hb.meas,hb.bound,hs,hm] with ω h1 h2 h3 h4
  have hw := (measurable_weight.smul (density_meas p ω)).aestronglyMeasurable (μ := slab)
  have hh := he (b ω) (view H ω) hw
    ((h2.and h3).mono fun _ h => ⟨(abs_of_nonneg h.1.1).trans_le h.1.2,h.2⟩)
  have hf : eLpNorm' (weight • view H ω) 2 slab < ∞ := by
    refine lt_of_le_of_lt (eLpNorm'_mono_ae (g := view H ω) (by norm_num) ?_) ?_
    · filter_upwards [slab_time_ae] with y hy
      change ‖weight y * view H ω y‖ ≤ _
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (weight_unit hy.2)
    · have h := h4.eLpNorm_lt_top
      rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top h4.aestronglyMeasurable] at h
      simpa using h
  have hn := (hc (linearInput b (view H)) ω (h1.mul (density_meas p ω))).trans_lt
    (ENNReal.mul_lt_top hC (hh.trans_lt (ENNReal.mul_lt_top hE hf)))
  intro ht
  rw [ht,ENNReal.top_rpow_of_pos (one_div_pos.mpr ha)] at hn
  exact lt_irrefl _ hn

end Unified.Local20.Single
