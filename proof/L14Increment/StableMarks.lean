import L14Increment.Pareto

/-! The actual stable truncation on [s,M]. Quantile probabilities
are multiplied by the original tail intensity at s. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open scoped Topology NNReal ENNReal
namespace SHEUnified.L14Increment
variable {d p q A B α γ σ : ℝ}

variable {s M t : ℝ}

def fraction (α s z : ℝ) := (s/z)^α
def rate (a : Stable.Index) (s : ℝ) := Stable.coefficient a / (a.val * s^a.val)

theorem meas_fraction (α s : ℝ) : Measurable (fraction α s) := by
  unfold fraction
  fun_prop

theorem fraction_pos (α : ℝ) (hs : 0 < s) (ht : 0 < t) : 0 < fraction α s t :=
  Real.rpow_pos_of_pos (div_pos hs ht) _

theorem fraction_le (ha : 0 < α) (hs : 0 < s) (st : s ≤ t) :
    fraction α s t ≤ 1 := Real.rpow_le_one
      (div_nonneg hs.le (hs.trans_le st).le) ((div_le_one (hs.trans_le st)).mpr st) ha.le

theorem fraction_lower (ha : 0 < α) (hs : 0 < s) (hq : 0 < q) :
    fraction α s (lower α s q) = q := by
  rw [fraction,lower,tail,Real.rpow_neg hq.le,
    show s / (s * (q ^ α⁻¹)⁻¹) = q^α⁻¹ by field_simp,
    Real.rpow_inv_rpow hq.le ha.ne']

theorem lower_fraction (ha : 0 < α) (hs : 0 < s) (ht : 0 < t) :
    lower α s (fraction α s t) = t := by
  rw [lower,tail,Real.rpow_neg (fraction_pos α hs ht).le,fraction,
    Real.rpow_rpow_inv (div_nonneg hs.le ht.le) ha.ne']
  field_simp

theorem lower_le_iff (ha : 0 < α) (hs : 0 < s) (hq : 0 < q) (ht : 0 < t) :
    lower α s q ≤ t ↔ fraction α s t ≤ q := by
  rw [lower,tail,Real.rpow_neg hq.le,← div_eq_mul_inv,div_le_iff₀ (by positivity),
    ← div_le_iff₀' ht,← Real.rpow_le_rpow_iff (div_nonneg hs.le ht.le)
      (Real.rpow_nonneg hq.le _) ha,Real.rpow_inv_rpow hq.le ha.ne',fraction]

theorem rate_pos (a : Stable.Index) (hs : 0 < s) : 0 < rate a s :=
  div_pos (Stable.coefficient_pos a)
    (mul_pos (zero_lt_one.trans a.property.1) (Real.rpow_pos_of_pos hs _))

theorem marks_interval (a : Stable.Index) (hs : 0 < s) (st : s ≤ t) :
    Stable.marks a (Ioc s t) = ENNReal.ofReal (rate a s * (1-fraction a.val s t)) := by
  have ht := hs.trans_le st
  have ha := zero_lt_one.trans a.property.1
  have e : Ioc s t = Ioi s \ Ioi t := by ext; simp
  have e' : rate a s * (1-fraction a.val s t) = rate a s - rate a t := by
    rw [mul_sub,mul_one,fraction,Real.div_rpow hs.le ht.le]
    unfold rate
    field_simp
  rw [e,measure_sdiff (Ioi_subset_Ioi st) measurableSet_Ioi.nullMeasurableSet
    (by rw [Stable.marks_above a ht]; exact ENNReal.ofReal_ne_top),
    Stable.marks_above a hs,Stable.marks_above a ht,e',ENNReal.ofReal_sub _ (rate_pos a ht).le]
  rfl

theorem quantile_cdf (ha : 0 < α) (hs : 0 < s) (sm : s ≤ M) (ht : s ≤ t) :
    quantiles (fraction α s M) (lower α s ⁻¹' Iic t) =
      ENNReal.ofReal (1 - fraction α s (min M t)) := by
  have hm := hs.trans_le sm
  have pt := hs.trans_le ht
  have hd := fraction_pos α hs hm
  have c : fraction α s (min M t) = max (fraction α s M) (fraction α s t) := by
    unfold fraction
    rcases le_total M t with h|h
    · rw [min_eq_left h,max_eq_left (Real.rpow_le_rpow (by positivity : 0 ≤ s/t)
        (div_le_div_of_nonneg_left hs.le hm h) ha.le)]
    rw [min_eq_right h,max_eq_right (Real.rpow_le_rpow (by positivity : 0 ≤ s/M)
      (div_le_div_of_nonneg_left hs.le pt h) ha.le)]
  have e : lower α s ⁻¹' Iic t ∩ Icc (fraction α s M) 1 =
      Icc (fraction α s (min M t)) 1 := by
    rw [c]
    ext q
    exact ⟨fun h => ⟨max_le h.2.1 ((lower_le_iff ha hs (hd.trans_le h.2.1) pt).mp h.1),h.2.2⟩,
      fun h => ⟨(lower_le_iff ha hs (hd.trans_le (max_le_iff.mp h.1).1) pt).mpr
        (max_le_iff.mp h.1).2,(max_le_iff.mp h.1).1,h.2⟩⟩
  have m : Measurable (lower α s) := by unfold lower tail; fun_prop
  rw [quantiles,Measure.restrict_congr_set Ioc_ae_eq_Icc,
    Measure.restrict_apply (m measurableSet_Iic),e,Real.volume_Icc]

theorem pareto_marks (a : Stable.Index) (hs : 0 < s) (sm : s ≤ M) :
    (ENNReal.ofReal (rate a s) • quantiles (fraction a.val s M)).map (lower a.val s) =
      (Stable.marks a).restrict (Icc s M) := by
  let : NullSingletonClass (Stable.marks a) := by unfold Stable.marks; infer_instance
  have ha := zero_lt_one.trans a.property.1
  have hd := fraction_pos a.val hs (hs.trans_le sm)
  have m : Measurable (lower a.val s) := by unfold lower tail; fun_prop
  rw [← Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := Stable.marks a) (a := s) (b := M))]
  let : IsFiniteMeasure (ENNReal.ofReal (rate a s) • quantiles (fraction a.val s M)) :=
    ⟨by rw [smul_apply,smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  apply Measure.ext_of_Iic
  intro t
  rw [Measure.map_apply m measurableSet_Iic,smul_apply,smul_eq_mul,
    Measure.restrict_apply measurableSet_Iic,inter_comm,Ioc_inter_Iic]
  rcases le_or_gt s t with st|ts
  · rw [quantile_cdf ha hs sm st,marks_interval a hs (le_min sm st),
      ENNReal.ofReal_mul (rate_pos a hs).le]
  have e : lower a.val s ⁻¹' Iic t ∩ Ioc (fraction a.val s M) 1 = ∅ := by
    refine eq_empty_of_forall_notMem fun q h => ts.not_ge ?_
    exact le_trans (le_mul_of_one_le_right hs.le (tail_one ha hd.le h.2)) h.1
  rw [quantiles,Measure.restrict_apply (m measurableSet_Iic),e,measure_empty,mul_zero,
    Ioc_eq_empty_of_le ((min_le_right M t).trans ts.le),measure_empty]

theorem marks_quantiles (a : Stable.Index) (hs : 0 < s) (sm : s ≤ M) :
    ((Stable.marks a).restrict (Icc s M)).map (fraction a.val s) =
      ENNReal.ofReal (rate a s) • quantiles (fraction a.val s M) := by
  have m : Measurable (lower a.val s) := by unfold lower tail; fun_prop
  rw [← pareto_marks a hs sm,Measure.map_map (meas_fraction ..) m]
  rw [Measure.map_smul _ ((meas_fraction a.val s).comp m).aemeasurable]
  congr 1
  refine (Measure.map_congr (g:=id) ?_).trans Measure.map_id
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
  exact fraction_lower (zero_lt_one.trans a.property.1) hs
    ((fraction_pos a.val hs (hs.trans_le sm)).trans hq.1)

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.pareto_marks
#print axioms SHEUnified.L14Increment.marks_quantiles
