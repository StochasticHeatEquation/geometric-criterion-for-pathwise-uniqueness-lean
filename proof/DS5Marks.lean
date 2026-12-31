import Unified.ClockTail
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! The distribution and positive displacement for the original stable
    intensity. The band is closed. The lower-branch test is strict. -/
noncomputable section
open MeasureTheory Set Filter Real Unified.Stable
open scoped ENNReal
namespace DS5.Marks
set_option maxHeartbeats 1000000

variable (a : Index) {ε z t : ℝ}

def band (ε : ℝ) := Icc (1:ℝ) (1+ε)
def denom (a : Index) (ε : ℝ) := 1 - (1+ε)^(-a.val)
def cdf (a : Index) (ε z : ℝ) := (1 - z^(-a.val)) / denom a ε
def quantile (a : Index) (ε t : ℝ) := (1 - denom a ε * t)^((-a.val)⁻¹)
def raiseMark (a : Index) (ε z : ℝ) := quantile a ε (cdf a ε z + 1/2)

theorem normalizer (he : 0 < ε) : denom a ε ∈ Ioo (0:ℝ) 1 := by
  have h : 1 < 1+ε := by linarith
  have hn : -a.val < 0 := neg_neg_of_pos (zero_lt_one.trans a.property.1)
  exact ⟨sub_pos.mpr (rpow_lt_one_of_one_lt_of_neg h hn),
    sub_lt_self _ (rpow_pos_of_pos (zero_lt_one.trans h) _)⟩

theorem band_finite (ε : ℝ) : marks a (band ε) ≠ ∞ := by
  have hs : band ε ⊆ Ioi ((1:ℝ)/2) :=
    fun _ hx => lt_of_lt_of_le (by norm_num : (1:ℝ)/2 < 1) hx.1
  exact ne_top_of_le_ne_top
    ((marks_above a (by norm_num : (0:ℝ) < 1/2)).trans_lt ENNReal.ofReal_lt_top).ne
    (measure_mono hs)

theorem band_formula (hz : 1 ≤ z) :
    (marks a).real (Icc 1 z) = (coefficient a / a.val) * (1 - z^(-a.val)) := by
  have ha : 0 < a.val := zero_lt_one.trans a.property.1
  have hz' := zero_lt_one.trans_le hz
  haveI : NullSingletonClass (marks a) := by unfold marks; infer_instance
  have ee : Icc 1 z =ᵐ[marks a] (Ioi 1 \ Ioi z) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp
      (measure_singleton (μ:=marks a) (1:ℝ))] with x hx
    have hx' : x ≠ 1 := hx
    simp only [mem_Icc,Set.mem_sdiff,mem_Ioi,not_lt]
    exact and_congr ⟨fun h => lt_of_le_of_ne h (Ne.symm hx'),fun h => h.le⟩ Iff.rfl
  have fin : marks a (Ioi 1) ≠ ∞ := by rw [marks_above a zero_lt_one]; finiteness
  have p1 := (tailConstant_pos a zero_lt_one).le
  have pz := (tailConstant_pos a hz').le
  unfold tailConstant at p1 pz
  rw [measureReal_congr ee,measureReal_sdiff (Ioi_subset_Ioi hz) measurableSet_Ioi fin,
    measureReal_def,measureReal_def,marks_above a zero_lt_one,marks_above a hz',
    ENNReal.toReal_ofReal p1,
    ENNReal.toReal_ofReal pz,one_rpow,mul_one,Real.rpow_neg hz'.le]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem band_mass_pos (he : 0 < ε) : 0 < (marks a).real (band ε) := by
  rw [band,band_formula a (by linarith : (1:ℝ) ≤ 1+ε)]
  exact mul_pos (div_pos (coefficient_pos a) (zero_lt_one.trans a.property.1))
    (normalizer a he).1

theorem exact_cdf (he : 0 < ε) (hz : 1 ≤ z) :
    (marks a).real (Icc 1 z) / (marks a).real (band ε) = cdf a ε z := by
  rw [band,band_formula a hz,band_formula a (by linarith : (1:ℝ) ≤ 1+ε)]
  exact mul_div_mul_left _ _ (div_pos (coefficient_pos a) (zero_lt_one.trans a.property.1)).ne'

theorem cdf_meas (ε : ℝ) : Measurable (cdf a ε) := by
  unfold cdf
  fun_prop

theorem quantile_meas (ε : ℝ) : Measurable (quantile a ε) := by
  unfold quantile
  fun_prop

theorem cdf_bounds (he : 0 < ε) (hz : z ∈ band ε) : cdf a ε z ∈ Icc (0:ℝ) 1 := by
  have h := (normalizer a he).1
  have hn := (neg_neg_of_pos (zero_lt_one.trans a.property.1)).le
  have hz' := zero_lt_one.trans_le hz.1
  have hi := rpow_le_rpow_of_nonpos zero_lt_one hz.1 hn
  rw [one_rpow] at hi
  exact ⟨div_nonneg (sub_nonneg.mpr hi) h.le,(div_le_one h).mpr
    (sub_le_sub_left (rpow_le_rpow_of_nonpos hz' hz.2 hn) _)⟩

theorem base_pos (he : 0 < ε) (ht : t ≤ 1) : 0 < 1 - denom a ε * t := by
  have hd := normalizer a he
  exact sub_pos.mpr ((mul_le_of_le_one_right hd.1.le ht).trans_lt hd.2)

theorem quantile_strict (he : 0 < ε) : StrictMonoOn (quantile a ε) (Icc (0:ℝ) 1) := by
  intro x hx y hy hxy
  have hn := neg_neg_of_pos (zero_lt_one.trans a.property.1)
  exact rpow_lt_rpow_of_neg (base_pos a he hy.2)
    (sub_lt_sub_left (mul_lt_mul_of_pos_left hxy (normalizer a he).1) _) (inv_neg_iff.mpr hn)

theorem cdf_quantile (he : 0 < ε) (ht : t ≤ 1) :
    cdf a ε (quantile a ε t) = t := by
  have ha : -a.val ≠ 0 := neg_ne_zero.mpr (zero_lt_one.trans a.property.1).ne'
  rw [cdf,quantile,rpow_inv_rpow (base_pos a he ht).le ha,sub_sub_cancel]
  exact mul_div_cancel_left₀ _ (normalizer a he).1.ne'

theorem quantile_cdf (he : 0 < ε) (hz : 1 ≤ z) :
    quantile a ε (cdf a ε z) = z := by
  have ha : -a.val ≠ 0 := neg_ne_zero.mpr (zero_lt_one.trans a.property.1).ne'
  rw [quantile,cdf,mul_div_cancel₀ _ (normalizer a he).1.ne',sub_sub_cancel]
  exact rpow_rpow_inv (zero_le_one.trans hz) ha

theorem quantile_bounds (he : 0 < ε) (ht : t ∈ Icc (0:ℝ) 1) :
    quantile a ε t ∈ band ε := by
  have m := (quantile_strict a he).monotoneOn
  have hz : quantile a ε 0 = 1 := by simp [quantile]
  have ho : quantile a ε 1 = 1+ε := by
    have e : cdf a ε (1+ε) = 1 := div_self (normalizer a he).1.ne'
    exact (congrArg (quantile a ε) e.symm).trans (quantile_cdf a he (by linarith))
  exact ⟨hz.symm.trans_le (m (by norm_num) ht ht.1),(m ht (by norm_num) ht.2).trans_eq ho⟩

def gap (a : Index) (ε : ℝ) :=
  min (quantile a ε (1/2) - quantile a ε (1/4))
      (quantile a ε (3/4) - quantile a ε (1/2))

theorem gap_pos (he : 0 < ε) : 0 < gap a ε := by
  apply lt_min <;> apply sub_pos.mpr <;> apply quantile_strict a he <;> norm_num

theorem raised_bounds (he : 0 < ε) (hz : z ∈ band ε) (hl : cdf a ε z < 1/2) :
    raiseMark a ε z ∈ band ε ∧ cdf a ε (raiseMark a ε z) = cdf a ε z + 1/2 ∧
    gap a ε ≤ raiseMark a ε z - z ∧ raiseMark a ε z - z ≤ ε := by
  let t := cdf a ε z
  have ht : t ∈ Icc (0:ℝ) 1 := cdf_bounds a he hz
  have ht' : t+1/2 ∈ Icc (0:ℝ) 1 := by
    change t < 1/2 at hl
    exact ⟨by linarith [ht.1],by linarith⟩
  have hu := quantile_bounds a he ht'
  have m := (quantile_strict a he).monotoneOn
  refine ⟨hu,cdf_quantile a he ht'.2,?_,sub_le_iff_le_add.mpr
    (hu.2.trans (by linarith [hz.1]))⟩
  change gap a ε ≤ quantile a ε (t+1/2) - z
  have hz' : quantile a ε t = z := quantile_cdf a he hz.1
  rw [← hz']
  unfold gap
  rcases le_total t (1/4) with h|h
  · exact (min_le_left _ _).trans (sub_le_sub
      (m (by norm_num) ht' (by linarith [ht.1])) (m ht (by norm_num) h))
  · exact (min_le_right _ _).trans (sub_le_sub
      (m (by norm_num) ht' (by linarith)) (m ht (by norm_num) hl.le))

/-- The unnormalised image has exactly constant density on [0,1].
    In particular there is no atom at the branch point. -/
theorem cdf_law (he : 0 < ε) :
    ((marks a).restrict (band ε)).map (cdf a ε) =
      (marks a (band ε)).toNNReal • (volume.restrict (Icc (0:ℝ) 1)) := by
  haveI : IsFiniteMeasure ((marks a).restrict (band ε)) :=
    isFiniteMeasure_restrict.mpr (band_finite a ε)
  apply Measure.ext_of_Iic
  intro r
  apply (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [map_measureReal_apply (cdf_meas a ε) measurableSet_Iic,
    measureReal_restrict_apply (cdf_meas a ε measurableSet_Iic),
    measureReal_nnreal_smul_apply,measureReal_restrict_apply measurableSet_Iic]
  change (marks a).real (cdf a ε ⁻¹' Iic r ∩ band ε) =
    (marks a).real (band ε) * volume.real (Iic r ∩ Icc (0:ℝ) 1)
  by_cases hn : r < 0
  · have h1 : cdf a ε ⁻¹' Iic r ∩ band ε = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ hx =>
        hn.not_ge ((cdf_bounds a he hx.2).1.trans hx.1)
    have h2 : Iic r ∩ Icc (0:ℝ) 1 = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ hx => hn.not_ge (hx.2.1.trans hx.1)
    simp [h1,h2]
  by_cases hr : 1 ≤ r
  · have h1 : band ε ⊆ cdf a ε ⁻¹' Iic r :=
      fun x hx => (cdf_bounds a he hx).2.trans hr
    have h2 : Icc (0:ℝ) 1 ⊆ Iic r := fun _ hx => hx.2.trans hr
    rw [inter_eq_self_of_subset_right h1,inter_eq_self_of_subset_right h2,
      volume_real_Icc_of_le zero_le_one,sub_zero,mul_one]
  have ht : r ∈ Icc (0:ℝ) 1 := ⟨not_lt.mp hn,(not_le.mp hr).le⟩
  have hq := quantile_bounds a he ht
  have h1 : cdf a ε ⁻¹' Iic r ∩ band ε = Icc 1 (quantile a ε r) := by
    ext x
    constructor
    · rintro ⟨hl,hx⟩
      exact ⟨hx.1,(quantile_cdf a he hx.1).symm.trans_le
        ((quantile_strict a he).monotoneOn (cdf_bounds a he hx) ht hl)⟩
    · rintro ⟨hx,hx'⟩
      have hb : x ∈ band ε := ⟨hx,hx'.trans hq.2⟩
      refine ⟨?_,hb⟩
      exact ((quantile_strict a he).le_iff_le (cdf_bounds a he hb) ht).mp
        ((quantile_cdf a he hx).trans_le hx')
  have h2 : Iic r ∩ Icc (0:ℝ) 1 = Icc 0 r := by
    ext x
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans ht.2⟩⟩
  rw [h1,h2,volume_real_Icc_of_le ht.1,sub_zero,mul_comm]
  exact (div_eq_iff (band_mass_pos a he).ne').mp
    ((exact_cdf a he hq.1).trans (cdf_quantile a he ht.2))

theorem lower_half (he : 0 < ε) :
    (marks a).real {z | z ∈ band ε ∧ cdf a ε z < 1/2} = (marks a).real (band ε) / 2 := by
  have h := congrArg (fun ν : Measure ℝ => ν.real (Iio (1/2:ℝ))) (cdf_law a he)
  rw [map_measureReal_apply (cdf_meas a ε) measurableSet_Iio,
    measureReal_restrict_apply (cdf_meas a ε measurableSet_Iio),
    measureReal_nnreal_smul_apply,measureReal_restrict_apply measurableSet_Iio] at h
  have es : Iio (1/2:ℝ) ∩ Icc 0 1 = Ico 0 (1/2) := by
    ext x
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.le.trans (by norm_num)⟩⟩
  rw [es,Real.volume_real_Ico_of_le (by norm_num : (0:ℝ) ≤ 1/2),sub_zero,
    mul_one_div,inter_comm] at h
  exact h

#print axioms band_formula
#print axioms band_mass_pos
#print axioms exact_cdf
#print axioms quantile_strict
#print axioms cdf_quantile
#print axioms quantile_cdf
#print axioms gap_pos
#print axioms raised_bounds
#print axioms cdf_law
#print axioms lower_half
end DS5.Marks
