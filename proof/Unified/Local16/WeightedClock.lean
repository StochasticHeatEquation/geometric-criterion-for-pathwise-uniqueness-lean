import Unified.Local16.WeightedDamp
import Unified.Local16.WeightedHolder
import SheTheorem.PredictableSupport

/-! Pathwise α-clock bound at every input horizon r ≤ T, including
path-dependent choices of r. The estimate does not construct a stopping time. -/
open MeasureTheory Set Filter SheTheorem Unified Unified.Conv Unified.Stable
open scoped ENNReal NNReal Topology
noncomputable section
namespace Unified.Local16.Control

variable {a : Index} (c : Control a) {D : ℝ} {T r : ℝ≥0}
  {Ω : Type*} {u : Paths.Field Ω}

def weightedField (D : ℝ) (u : Paths.Field Ω) (ω : Ω) (p : ℝ × ℝ) :=
  ENNReal.ofReal (Weighted.w D p * (c.decay p.1.toNNReal * (u p.1.toNNReal ω p.2 : ℝ)))

theorem weightedField_meas [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    (D : ℝ) (hu : Paths.PredictableField F.predictable u) (ω : Ω) :
    Measurable (c.weightedField D u ω) := by
  have hm : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => u p.1.1 p.1.2 p.2) :=
    Measurable.mono hu (MeasurableSpace.prod_mono (SheTheorem.predictable_le_ambient F) le_rfl) le_rfl
  have hs : Measurable (fun p : ℝ × ℝ => u p.1.toNNReal ω p.2) :=
    hm.comp (((measurable_real_toNNReal.comp measurable_fst).prodMk
      (measurable_const (a := ω))).prodMk measurable_snd)
  have he : Measurable c.decay := by unfold decay; fun_prop
  exact ((Weighted.measurable_w D).mul ((he.comp (measurable_real_toNNReal.comp
    measurable_fst)).mul (NNReal.continuous_coe.measurable.comp hs))).ennreal_ofReal

theorem clock_slice (hD : 4 ≤ D) (hT : (T:ℝ) < 1) (u : Paths.Field Ω) (ω : Ω)
    {t : ℝ} (ht : 0 ≤ t) (htT : t ≤ (T:ℝ)) (y : ℝ) :
    let j := a.val * c.γ
    ‖c.weightedInput hD hT u t.toNNReal ω y‖ₑ ^ a.val ≤
      ENNReal.ofReal (Weighted.C^a.val) *
        (c.weightedField D u ω (t,y)^j * ENNReal.ofReal (Weighted.w D (t,y))^(a.val-j)) := by
  intro j
  have ha := zero_lt_one.trans a.property.1
  have hj : 0 < j := mul_pos ha ((one_div_pos.mpr ha).trans_le c.admissible.1)
  have hja : j < a.val := mul_lt_of_lt_one_right ha c.admissible.2
  have hs : t.toNNReal ≤ T := NNReal.coe_le_coe.mp (by rw [Real.coe_toNNReal t ht]; exact htT)
  have h := c.weighted_power hD hT hs u ω y
  dsimp only at h
  rw [Real.coe_toNNReal t ht] at h
  rw [← ofReal_norm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) ha.le]
  apply (ENNReal.ofReal_le_ofReal h).trans_eq
  have hw : 0 ≤ Weighted.w D (t,y) := heatKernel_nonneg _ _
  have hv := mul_nonneg (c.decay_pos t.toNNReal).le (NNReal.coe_nonneg (u t.toNNReal ω y))
  simp only [weightedField]
  rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hw hv) hj.le,
    ENNReal.ofReal_rpow_of_nonneg hw (sub_nonneg.mpr hja.le),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (mul_nonneg hw hv) _),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg Weighted.C_nonneg _),mul_comm
      ((_ * _) ^ j)]
  rfl

theorem weighted_clock [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    (hD : 4 ≤ D) (hT : (T:ℝ) < 1) (hr : r ≤ T)
    (hu : Paths.PredictableField F.predictable u) (ω : Ω) :
    let j := a.val * c.γ
    Tail.clock a.val 0 r (c.weightedInput hD hT u) ω ≤
      ENNReal.ofReal (Weighted.C^a.val) *
        (Weighted.l2 r (c.weightedField D u ω) ^ j * Weighted.holderC D a.val j) := by
  intro j
  have ha := zero_lt_one.trans a.property.1
  have hj : 0 < j := mul_pos ha ((one_div_pos.mpr ha).trans_le c.admissible.1)
  have hja : j < a.val := mul_lt_of_lt_one_right ha c.admissible.2
  have hr' := NNReal.coe_le_coe.mpr hr
  have hm := c.weightedField_meas D hu ω
  have hh := Weighted.clock_holder hD r.val_nonneg (hr'.trans_lt hT) a.property.2.le hj hja hm
  apply le_trans _ (mul_le_mul_right hh _)
  have hb : Measurable (fun p => c.weightedField D u ω p ^ j *
      ENNReal.ofReal (Weighted.w D p) ^ (a.val-j)) := (hm.pow_const j).mul ((Weighted.measurable_w D).ennreal_ofReal.pow_const (a.val-j))
  rw [Tail.clock,NNReal.coe_zero,← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    Weighted.strip,lintegral_prod _ hb.aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono fun y => c.clock_slice hD hT u ω ht.1.le (ht.2.le.trans hr') y

end Unified.Local16.Control
