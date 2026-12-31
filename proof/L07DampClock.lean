import L07DampSpace
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal
namespace Unified.Theory11.Damping07
open Unified Unified.Theory10 Unified.LinearInputs16 SHEUnified.R2
set_option maxHeartbeats 380000

variable {D : Option (ℝ × ℝ)} {l s t : ℝ≥0} {f : ℝ → ℝ} {C a : ℝ}


variable (D : Option (ℝ × ℝ)) (η : FiniteMeasure ℝ)


/-- The time-space density uses strict emission. In particular its value
    at the emission time is zero even for a measure with atoms. -/
def field (l : ℝ≥0) (a : ℝ) (p : ℝ × ℝ) :=
  if (l:ℝ) < p.1 then damp D η l a p.1 p.2 else 0

lemma field_meas (l : ℝ≥0) (a : ℝ) : Measurable (field D η l a) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_fst)
    (damp_meas D η l a) measurable_const

lemma column_pos (l : ℝ≥0) (r x : ℝ) : 0 ≤ column D η l r x :=
  integral_nonneg (fun y => (kt_bound D _ y x).1)

lemma field_pos (l : ℝ≥0) (a : ℝ) (p : ℝ × ℝ) : 0 ≤ field D η l a p := by
  unfold field
  split
  · exact mul_nonneg (Real.exp_pos _).le (column_pos D η _ _ _)
  exact le_rfl

lemma field_row (l : ℝ≥0) (ha : 0 ≤ a) (r : ℝ) :
    Integrable (fun x => field D η l a (r,x)) volume ∧
    (∫ x, ‖field D η l a (r,x)‖) ≤ η.toMeasure.real univ := by
  by_cases h : (l:ℝ) < r
  · have hn := l.val_nonneg.trans h.le
    have hs := Real.lt_toNNReal_iff_coe_lt.mpr h
    have hi := column_int D η hs
    have hc := column_read D η hs (f:=fun _ => (1:ℝ)) (C:=1)
      measurable_const (fun _ => by simp)
    rw [Real.coe_toNNReal _ hn] at hi hc
    simp only [mul_one] at hc
    refine ⟨?_,?_⟩
    · simp only [field,ite_eq_left h,damp]
      exact hi.const_mul _
    simp only [Real.norm_of_nonneg (field_pos D η l a _)]
    simp only [field,ite_eq_left h,
      damp,integral_const_mul]
    apply le_trans (mul_le_of_le_one_left (integral_nonneg (μ:=volume) (column_pos D η l r))
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha)
        (sub_nonneg.mpr h.le))))
    rw [hc]
    apply le_trans (le_abs_self _)
    rw [← Real.norm_eq_abs]
    simpa only [one_mul] using norm_integral_le_of_norm_le_const (μ:=η.toMeasure)
      (f:=fun y => stableTest D r.toNNReal (fun _ => 1) (l,y)) (C:=1)
      (ae_of_all _ fun y =>
        (stable_test_bound D r.toNNReal (φ:=fun _ => (1:ℝ)) (B:=1)
          measurable_const (fun _ => by simp)).2 (l,y))
  simp only [field,ite_eq_right h,norm_zero,integral_zero]
  exact ⟨integrable_zero _ _ _,measureReal_nonneg⟩

theorem field_int (l t : ℝ≥0) (ha : 0 ≤ a) :
    Integrable (field D η l a) (Clock.spaceTime t) := by
  rw [Clock.spaceTime,integrable_prod_iff (field_meas D η l a).aestronglyMeasurable]
  refine ⟨ae_of_all _ fun r => (field_row D η l ha r).1,?_⟩
  refine (integrable_const (η.toMeasure.real univ)).mono'
    (field_meas D η l a).norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
  filter_upwards with r
  rw [Real.norm_of_nonneg (integral_nonneg (fun x => norm_nonneg _))]
  exact (field_row D η l ha r).2

/-- Passing from the true product integral to an integral over the shifted interval. -/
theorem restrict_clock (l t : ℝ≥0) (a : ℝ) (F : ℝ × ℝ → ℝ)
    (hi : Integrable (fun p => field D η l a p * F p) (Clock.spaceTime t)) :
    (∫ p, field D η l a p * F p ∂Clock.spaceTime t) =
      ∫ r in Ioc (l:ℝ) (t:ℝ), ∫ x, damp D η l a r x * F (r,x) := by
  have he : Ioc (0:ℝ) (t:ℝ) ∩ Ioi (l:ℝ) = Ioc (l:ℝ) (t:ℝ) := by
    ext r
    simp only [mem_inter_iff,mem_Ioc,mem_Ioi]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨l.val_nonneg.trans_lt h.1,h.2⟩,h.1⟩⟩
  rw [Clock.spaceTime,integral_prod _ hi]
  conv_rhs => rw [← he,← setIntegral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with r
  by_cases hr : (l:ℝ) < r
  · rw [indicator_of_mem (mem_Ioi.mpr hr)]
    simp only [field,ite_eq_left hr]
  rw [indicator_of_notMem (show r ∉ Ioi (l:ℝ) from hr)]
  simp only [field,ite_eq_right hr,zero_mul,integral_zero]

theorem test_int (l t : ℝ≥0) (ha : 0 ≤ a)
    (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ C) :
    Integrable (fun p => field D η l a p * stableTest D t f (p.1.toNNReal,p.2))
      (Clock.spaceTime t) := by
  obtain ⟨m,b⟩ := stable_test_bound D t hf hb
  exact (field_int D η l t ha).mul_bdd
    (m.comp (measurable_fst.real_toNNReal.prodMk measurable_snd)).aestronglyMeasurable
    (ae_of_all _ fun p => b (p.1.toNNReal,p.2))

theorem test_clock (h : l ≤ t) (ha : 0 ≤ a)
    (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ C) :
    read D η l t a f +
      a * (∫ p, field D η l a p * stableTest D t f (p.1.toNNReal,p.2) ∂Clock.spaceTime t) =
      if l = t then ∫ y, f y ∂η.toMeasure else ∫ y, stableTest D t f (l,y) ∂η.toMeasure := by
  rw [restrict_clock D η l t a (fun p => stableTest D t f (p.1.toNNReal,p.2))
    (test_int D η l t ha hf hb)]
  exact read_damping D η h a hf hb

end Unified.Theory11.Damping07
#print axioms Unified.Theory11.Damping07.field_int
#print axioms Unified.Theory11.Damping07.test_clock
