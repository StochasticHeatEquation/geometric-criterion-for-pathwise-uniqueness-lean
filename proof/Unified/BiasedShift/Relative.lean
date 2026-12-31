import Unified.BiasedShift.RestorePred

noncomputable section
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal Topology
namespace Unified.BiasedShift
open Unified.Local16 ClockRoot Window05

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {F : Filtration ℝ≥0 mΩ}
  {α : ℝ} {r s δ : ℝ≥0}

def scaledRelative (r s : ℝ≥0) (α : ℝ) (H : ℝ≥0 → Ω → ℝ → ℝ) (t : ℝ≥0) (ω : Ω) (y : ℝ) :=
  (s:ℝ)^(ν α) * H (time r s t) ω (space s y)

def relativeAmp (r s : ℝ≥0) (α : ℝ) (H : ℝ≥0 → Ω → ℝ → ℝ) : Paths.Field Ω :=
  fun t ω y => |scaledRelative r s α H t ω y|.toNNReal

theorem scaledRelative_pred (hs : 0 < s) {H : ℝ≥0 → Ω → ℝ → ℝ} (hH : Unified.Tail.Pred F H) :
    Unified.Tail.Pred (segment F r s) (scaledRelative r s α H) := by
  letI : MeasurableSpace (ℝ≥0 × Ω) := (segment F r s).predictable
  have ht := time_predictable F r hs
  have hm : Measurable (space s) := by unfold space; fun_prop
  exact measurable_const.mul (Measurable.comp hH (ht.prodMap hm))

theorem relativeAmp_pred (hs : 0 < s) {H : ℝ≥0 → Ω → ℝ → ℝ} (hH : Unified.Tail.Pred F H) :
    Paths.PredictableField (segment F r s).predictable (relativeAmp r s α H) := by
  letI : MeasurableSpace (ℝ≥0 × Ω) := (segment F r s).predictable
  exact measurable_real_toNNReal.comp (scaledRelative_pred (α:=α) (r:=r) hs hH).norm

theorem restore_scaledRelative_eq (hs : 0 < s) (H : ℝ≥0 → Ω → ℝ → ℝ) {t : ℝ≥0}
    (ht : t ∈ Ioc r (time r s δ)) (ω : Ω) (y : ℝ) :
    restoreV r s δ α (scaledRelative r s α H) t ω y = H t ω y := by
  rw [restoreV,ite_eq_left ht]
  unfold scaledRelative
  have hpos : 0 < (s:ℝ)^(ν α) := Real.rpow_pos_of_pos hs _
  have h1 : time r s ((t-r)/s)=t := by rw [time,mul_div_cancel₀ _ hs.ne',add_tsub_cancel_of_le ht.1.le]
  have h2 : space s (back s y)=y := by
    unfold space back
    exact mul_div_cancel₀ _ (Real.sqrt_pos_of_pos hs).ne'
  rw [h1,h2,smul_eq_mul,← mul_assoc,inv_mul_cancel₀ hpos.ne',one_mul]

theorem scaledRelative_clock (ha : 0 < α) (hs : 0 < s) {H : ℝ≥0 → Ω → ℝ → ℝ}
    (hH : Unified.Tail.Pred F H) (ω : Ω) :
    Unified.Tail.clock α 0 δ (scaledRelative r s α H) ω = Unified.Tail.clock α r (time r s δ) H ω := by
  rw [← restoreV_clock ha hs (scaledRelative_pred (α:=α) (r:=r) hs hH)]
  unfold Unified.Tail.clock
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  apply lintegral_congr
  intro y
  have ht0 : 0 ≤ t := r.val_nonneg.trans ht.1.le
  have ht' : t.toNNReal ∈ Ioc r (time r s δ) :=
    ⟨Real.lt_toNNReal_iff_coe_lt.mpr ht.1,Real.toNNReal_le_iff_le_coe.mpr ht.2⟩
  rw [restore_scaledRelative_eq hs H ht' ω y]

theorem relativeAmp_clock (ha : 0 < α) (hs : 0 < s) {H : ℝ≥0 → Ω → ℝ → ℝ}
    (hH : Unified.Tail.Pred F H) (ω : Ω) :
    accrued α (relativeAmp r s α H) ω δ = Unified.Tail.clock α r (time r s δ) H ω := by
  rw [← scaledRelative_clock ha hs hH]
  unfold accrued Unified.Tail.clock Clock.spaceTime
  rw [NNReal.coe_zero,lintegral_prod _ (Clock.measurable_power (relativeAmp_pred (α:=α) (r:=r) hs hH) α ω).aemeasurable]
  apply lintegral_congr
  intro t
  apply lintegral_congr
  intro y
  unfold Clock.power relativeAmp
  rw [← ENNReal.ofReal_coe_nnreal,Real.coe_toNNReal _ (abs_nonneg _), Real.eNorm_eq_ofReal_abs]

theorem relativeAmp_cap_clock (ha : 0 < α) (hs : 0 < s) {H : ℝ≥0 → Ω → ℝ → ℝ}
    (hH : Unified.Tail.Pred F H) (ω : Ω) (m : ℝ≥0∞) {t : ℝ≥0}
    (ht : t ≤ hit δ α (relativeAmp r s α H) m ω) :
    Unified.Tail.clock α r (time r s t) H ω ≤ m := by
  rw [← relativeAmp_clock ha hs hH]
  exact (accrued_mono α (relativeAmp r s α H) ω ht).trans (cap_B (T:=δ) (a:=α) (v:=relativeAmp r s α H) (m:=m) ω)

end Unified.BiasedShift
