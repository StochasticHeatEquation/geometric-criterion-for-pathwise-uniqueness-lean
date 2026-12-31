import Unified.BiasedShift.Relative

noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal Topology
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual (amplitude amplitude_pred)
namespace Unified.BiasedShift
open Unified.Local16 ClockRoot Window05 ShortInput05

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {F : Filtration ℝ≥0 mΩ}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
  {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ}
  {α γ D : ℝ} {δ r s : ℝ≥0} {c : Scheme α} {d : Driver P F α}

def scalarScale (s : ℝ≥0) (α γ : ℝ) :=
  (scale s (k α γ))^γ / (s:ℝ)^(ν α)

theorem scalarScale_nonneg (hs : 0 < s) : 0 ≤ scalarScale s α γ := by
  unfold scalarScale
  exact div_nonneg (Real.rpow_nonneg (scale_pos hs _).le _) (Real.rpow_nonneg hs.le _)

theorem segmentAmp_dominated (h : Range α γ) (hs : 0 < s) (c : Scheme α)
    (hD : 1+(δ:ℝ) ≤ D) (ω : Ω) (z : ℝ × ℝ) (hz : z.1 ∈ Ioc (0:ℝ) (δ:ℝ)) :
    (segmentAmp hs c γ D X u r δ z.1.toNNReal ω z.2 : ℝ) ≤
      scalarScale s α γ * (relativeAmp r s α (scalar (amplitude c γ u)) z.1.toNNReal ω z.2 : ℝ) := by
  have hp := Real.toNNReal_pos.mpr hz.1
  have hle := Real.toNNReal_le_iff_le_coe.mpr hz.2
  have hbound : 1 ≤ initial X r s α γ D ω := initial_ge _ _ _ _ _ _ _
  have hb : 0 < initial X r s α γ D ω := zero_lt_one.trans_le hbound
  have hw : 0 ≤ w D 0 z := heatKernel_nonneg _ _
  have hw1 := w_le hD hz.2 0
  have hright : 0 ≤ (s:ℝ)^(ν α) * (amplitude c γ u (time r s z.1.toNNReal) ω (space s z.2) : ℝ) :=
    mul_nonneg (Real.rpow_nonneg hs.le _) (NNReal.coe_nonneg _)
  rw [segmentAmp,Real.coe_toNNReal _ (test_nonneg hs c γ D X u r _ _ _ _),test,ite_eq_left ⟨hp,hle⟩,
    zoom_amplitude hs c γ u,relativeAmp,scaledRelative,scalar,abs_of_nonneg hright,Real.coe_toNNReal _ hright]
  have hzoom : 0 ≤ (scale s (k α γ))^γ * (amplitude c γ u (time r s z.1.toNNReal) ω (space s z.2) : ℝ) :=
    mul_nonneg (Real.rpow_nonneg (scale_pos hs _).le _) (NNReal.coe_nonneg _)
  calc
    _ ≤ heatKernel (D-(z.1.toNNReal:ℝ)) (0-z.2) * ((scale s (k α γ))^γ * (amplitude c γ u (time r s z.1.toNNReal) ω (space s z.2) : ℝ)) :=
      div_le_self (mul_nonneg (heatKernel_nonneg _ _) hzoom) hbound
    _ ≤ (scale s (k α γ))^γ * (amplitude c γ u (time r s z.1.toNNReal) ω (space s z.2) : ℝ) := by
      rw [Real.coe_toNNReal _ hz.1.le]
      exact mul_le_of_le_one_left hzoom hw1
    _ = _ := by unfold scalarScale; field_simp [(Real.rpow_pos_of_pos hs (ν α)).ne']

theorem segmentAmp_accrued_le (h : Range α γ) (hs : 0 < s) (c : Scheme α)
    (hD : 1+(δ:ℝ) ≤ D) (ω : Ω) :
    accrued α (segmentAmp hs c γ D X u r δ) ω δ ≤
      ENNReal.ofReal (scalarScale s α γ)^α * accrued α (relativeAmp r s α (scalar (amplitude c γ u))) ω δ := by
  unfold accrued
  rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (a_pos h).le ENNReal.ofReal_ne_top)]
  apply lintegral_mono_ae
  rw [RegularizedBounds.window]
  filter_upwards [ae_restrict_mem (RegularizedBounds.strip_meas δ)] with z hz
  have hdom := segmentAmp_dominated (X:=X) (u:=u) (r:=r) h hs c hD ω z ⟨hz.1.1,hz.1.2.le⟩
  unfold Clock.power
  rw [← ENNReal.ofReal_coe_nnreal,← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.mul_rpow_of_nonneg _ _ (a_pos h).le,← ENNReal.ofReal_mul (scalarScale_nonneg (α:=α) (γ:=γ) hs)]
  exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hdom) (a_pos h).le

theorem scalar_pred_from_paths {b : Paths.Field Ω} (hb : Paths.PredictableField F.predictable b) :
    Unified.Tail.Pred F (scalar b) := by
  letI : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  exact NNReal.continuous_coe.measurable.comp hb

theorem segmentAmp_finite (h : Range α γ) (hs : 0 < s)
    (hD : 1+(δ:ℝ) ≤ D) (hp : SchemePath d c γ μ X u) :
    ∀ᵐ ω ∂P, accrued α (segmentAmp hs c γ D X u r δ) ω δ ≠ ∞ := by
  obtain ⟨_,_,hd⟩ := Window05.original_inputs hp
  have hpred := scalar_pred_from_paths (amplitude_pred c γ hd.predictable)
  filter_upwards [regularized_global_clock hp] with ω hw
  have hf := (hw (time r s δ)).2.2
  have hle : Unified.Tail.clock α r (time r s δ) (scalar (amplitude c γ u)) ω ≤
      Unified.Tail.clock α 0 (time r s δ) (scalar (amplitude c γ u)) ω :=
    lintegral_mono_set (Ioc_subset_Ioc_left r.val_nonneg)
  have hfin : accrued α (relativeAmp r s α (scalar (amplitude c γ u))) ω δ ≠ ∞ := by
    rw [relativeAmp_clock (a_pos h) hs hpred]
    exact ne_top_of_le_ne_top hf.ne hle
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (a_pos h).le ENNReal.ofReal_ne_top) hfin)
    (segmentAmp_accrued_le h hs c hD ω)

end Unified.BiasedShift
