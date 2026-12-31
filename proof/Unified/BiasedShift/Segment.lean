import Unified.BiasedShift.ClockHit

noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal Topology
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual (amplitude amplitude_pred)
namespace Unified.BiasedShift
open Unified.Local16 ClockRoot ShortInput05
open Window05

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {F : Filtration ℝ≥0 mΩ} {X : Paths.Process Ω} {u : Paths.Field Ω}
  {α γ D : ℝ} {δ r s : ℝ≥0}

def segmentAmp (hs : 0 < s) (c : Scheme α) (γ D : ℝ) (X : Paths.Process Ω)
    (u : Paths.Field Ω) (r δ : ℝ≥0) : Paths.Field Ω :=
  fun t ω z => (test hs c γ D X u r (fun _ => δ) t ω z).toNNReal

theorem test_nonneg (hs : 0 < s) (c : Scheme α) (γ D : ℝ) (X : Paths.Process Ω)
    (u : Paths.Field Ω) (r : ℝ≥0) (τ : Ω → ℝ≥0) (v : ℝ≥0) (ω : Ω) (z : ℝ) :
    0 ≤ test hs c γ D X u r τ v ω z := by
  unfold test
  split
  · exact div_nonneg (mul_nonneg (heatKernel_nonneg _ _) (NNReal.coe_nonneg _))
      (zero_le_one.trans (initial_ge _ _ _ _ _ _ _))
  · exact le_rfl

theorem segmentAmp_predictable (hs : 0 < s) (c : Scheme α) (hD : 0 < D)
    (hx : Adapted F X) (hu : Paths.PredictableField F.predictable u) :
    Paths.PredictableField (segment F r s).predictable (segmentAmp hs c γ D X u r δ) :=
  measurable_real_toNNReal.comp (test_pred hx hu hs c γ hD (isStoppingTime_const (segment F r s) δ))

theorem segmentAmp_cost (h : Range α γ) (hs : 0 < s) (c : Scheme α)
    (ω : Ω) (z : ℝ × ℝ) (hz : z.1 ∈ Ioc (0:ℝ) (δ:ℝ)) :
    Clock.power (segmentAmp hs c γ D X u r δ) α ω z =
      ENNReal.ofReal ((initial X r s α γ D ω)⁻¹)^α *
      cost α D 0 (amplitude (zoom hs γ c) γ (field u r s α γ)) ω z := by
  have hp := Real.toNNReal_pos.mpr hz.1
  have hle := Real.toNNReal_le_iff_le_coe.mpr hz.2
  have hb : 0 < initial X r s α γ D ω := zero_lt_one.trans_le (initial_ge _ _ _ _ _ _ _)
  have hw : 0 ≤ w D 0 z := heatKernel_nonneg _ _
  have hamp : 0 ≤ (amplitude (zoom hs γ c) γ (field u r s α γ) z.1.toNNReal ω z.2 : ℝ) := NNReal.coe_nonneg _
  unfold Clock.power segmentAmp
  rw [← ENNReal.ofReal_coe_nnreal,Real.coe_toNNReal _ (test_nonneg hs c γ D X u r _ _ _ _),test,ite_eq_left ⟨hp,hle⟩]
  simp only [Real.coe_toNNReal _ hz.1.le]
  unfold cost
  rw [abs_of_nonneg (mul_nonneg hw hamp),← ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hw hamp) (a_pos h).le,
    ← ENNReal.mul_rpow_of_nonneg _ _ (a_pos h).le,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hb.le)]
  congr 1
  unfold w
  ring

theorem segmentAmp_accrued (h : Range α γ) (hs : 0 < s) (c : Scheme α)
    (ω : Ω) {t : ℝ≥0} (ht : t ≤ δ) :
    accrued α (segmentAmp hs c γ D X u r δ) ω t =
    normalizedCost α γ D 0 (zoom hs γ c) (field u r s α γ) (initial X r s α γ D ω) t ω := by
  unfold accrued normalizedCost
  apply lintegral_congr_ae
  rw [RegularizedBounds.window]
  filter_upwards [ae_restrict_mem (RegularizedBounds.strip_meas t)] with z hz
  exact segmentAmp_cost h hs c ω z ⟨hz.1.1,hz.1.2.le.trans (NNReal.coe_le_coe.mpr ht)⟩

theorem segmentAmp_holder (h : Range α γ) (hs : 0 < s) (c : Scheme α)
    (hD : 1+(δ:ℝ) ≤ D) (hD' : D ≤ 128)
    (hu : Paths.PredictableField F.predictable u)
    (ω : Ω) {t : ℝ≥0} (ht : t ≤ δ) :
    accrued α (segmentAmp hs c γ D X u r δ) ω t ≤
      (δ:ℝ≥0∞)^(κ α γ) * holderCost α (j α γ) *
      (normalizedSquare D 0 (field u r s α γ) (initial X r s α γ D ω) t ω)^(j α γ/2) := by
  rw [segmentAmp_accrued h hs c ω ht]
  exact normalizedCost_holder h (field_predictable hu r hs α γ) (zoom hs γ c) hD hD'
    0 ht ω (initial_ge _ _ _ _ _ _ _)

theorem test_clock_eq (h : Range α γ) (hs : 0 < s) (c : Scheme α)
    (hx : Adapted F X) (hu : Paths.PredictableField F.predictable u) (hD : 0 < D)
    (τ : Ω → ℝ≥0) (hτ : IsStoppingTime (segment F r s) (fun ω => (τ ω : WithTop ℝ≥0)))
    (hle : ∀ ω, τ ω ≤ δ) (ω : Ω) :
    Unified.Tail.clock α 0 δ (test hs c γ D X u r τ) ω =
      accrued α (segmentAmp hs c γ D X u r δ) ω (τ ω) := by
  let G := test hs c γ D X u r τ
  have hp : Unified.Tail.Pred (segment F r s) G := test_pred hx hu hs c γ hD hτ
  have hm : Measurable (fun z : ℝ × ℝ => ‖G z.1.toNNReal ω z.2‖ₑ ^ α) :=
    ((hp.meas.comp (measurable_prodMk_left (x:=ω))).eNorm.pow_const α)
  unfold Unified.Tail.clock accrued Clock.spaceTime
  rw [NNReal.coe_zero,lintegral_prod _ (Clock.measurable_power (segmentAmp_predictable hs c hD hx hu) α ω).aemeasurable,
    ← lintegral_indicator measurableSet_Ioc,← lintegral_indicator measurableSet_Ioc]
  apply lintegral_congr
  intro t
  by_cases ht : t ∈ Ioc (0:ℝ) (τ ω:ℝ)
  · have ht' : t ∈ Ioc (0:ℝ) (δ:ℝ) := ⟨ht.1,ht.2.trans (NNReal.coe_le_coe.mpr (hle ω))⟩
    rw [indicator_of_mem ht,indicator_of_mem ht']
    apply lintegral_congr
    intro z
    have ht0 := Real.toNNReal_pos.mpr ht.1
    have htt := Real.toNNReal_le_iff_le_coe.mpr ht.2
    have htt' := htt.trans (hle ω)
    rw [← ofReal_norm,Real.norm_of_nonneg (test_nonneg hs c γ D X u r τ _ _ _)]
    unfold Clock.power segmentAmp test
    rw [ite_eq_left ⟨ht0,htt⟩,ite_eq_left ⟨ht0,htt'⟩,← ENNReal.ofReal_coe_nnreal,
      Real.coe_toNNReal _ (div_nonneg (mul_nonneg (heatKernel_nonneg _ _) (NNReal.coe_nonneg _))
        (zero_le_one.trans (initial_ge _ _ _ _ _ _ _)))]
  · rw [indicator_of_notMem ht]
    by_cases ht' : t ∈ Ioc (0:ℝ) (δ:ℝ)
    · rw [indicator_of_mem ht']
      have hno : ¬ (0 < t.toNNReal ∧ t.toNNReal ≤ τ ω) :=
        fun h => ht ⟨ht'.1,Real.toNNReal_le_iff_le_coe.mp h.2⟩
      simp only [test,ite_eq_right hno,eNorm_zero,ENNReal.zero_rpow_of_pos (a_pos h),lintegral_zero]
    · rw [indicator_of_notMem ht']

end Unified.BiasedShift
