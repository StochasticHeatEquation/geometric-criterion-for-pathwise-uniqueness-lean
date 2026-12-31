import L07DampTest
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal
namespace Unified.Theory11.Damping07
open Unified Unified.Theory10 Unified.LinearInputs16 SHEUnified.R2
set_option maxHeartbeats 380000

variable {D : Option (ℝ × ℝ)} {l s t : ℝ≥0} {f : ℝ → ℝ} {C a : ℝ}


variable (D : Option (ℝ × ℝ)) (η : FiniteMeasure ℝ)


private lemma piece (u : Set ℝ) (hu : MeasurableSet u) (F : ℝ → ℝ) :
    (∫ x in u, F x) = ∫ x, F x * u.indicator (fun _ => (1:ℝ)) x := by
  rw [← integral_indicator hu]
  apply integral_congr_ae
  filter_upwards with x
  by_cases h : x ∈ u
  · simp only [indicator_of_mem h,mul_one]
  simp only [indicator_of_notMem h,mul_zero]

theorem column_semigroup (hls : l < s) (hst : s < t) :
    flow D volume (column D η l s) ((t:ℝ)-s) =ᵐ[volume] column D η l t := by
  have hm : Measurable (column D η l s) :=
    (column_meas D η l).comp measurable_prodMk_left
  have hi := column_int D η hls
  have h₁ := flow_int D (sub_pos.mpr (NNReal.coe_lt_coe.mpr hst)) hm hi
  have h₂ := column_int D η (hls.trans hst)
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun _ _ _ => h₁.integrableOn) (fun _ _ _ => h₂.integrableOn)
  intro u hu _
  let f := u.indicator (fun _ => (1:ℝ))
  have hf : Measurable f := measurable_const.indicator hu
  have hb : ∀ x, ‖f x‖ ≤ 1 := by
    intro x
    by_cases h : x ∈ u <;> simp [f,h]
  rw [piece u hu,piece u hu,flow_test D hst hm hi hf hb,column_step D η hls hst hf hb,
    column_read D η (hls.trans hst) hf hb]

def sweep (l t : ℝ≥0) (a r x : ℝ) :=
  ∫ y, damp D η l a r y * stableKernel D ((t:ℝ)-r) y x

lemma damp_meas (l : ℝ≥0) (a : ℝ) :
    Measurable (fun p : ℝ × ℝ => damp D η l a p.1 p.2) :=
  (Real.continuous_exp.measurable.comp
    (measurable_const.mul (measurable_fst.sub_const _))).mul (column_meas D η l)

lemma sweep_meas (l t : ℝ≥0) (a : ℝ) :
    Measurable (fun p : ℝ × ℝ => sweep D η l t a p.1 p.2) := by
  have hm : Measurable (fun p : (ℝ × ℝ) × ℝ =>
      damp D η l a p.1.1 p.2 * stableKernel D ((t:ℝ)-p.1.1) p.2 p.1.2) :=
    ((damp_meas D η l a).comp (measurable_fst.fst.prodMk measurable_snd)).mul
      ((stableKernel_joint D).comp (((measurable_const.sub measurable_fst.fst).prodMk
        measurable_snd).prodMk measurable_fst.snd))
  exact (hm.stronglyMeasurable.integral_prod_right' (ν:=volume)).measurable

/-- Identification of the genuine integrand in the convolution, including
    the space-variable null set needed for time integration. -/
theorem sweep_identity (l t : ℝ≥0) (a : ℝ) :
    ∀ᵐ x ∂volume, ∀ᵐ r ∂volume.restrict (Ioc (l:ℝ) (t:ℝ)),
      sweep D η l t a r x = Real.exp (-a * (r-l)) * column D η l t x := by
  have hm : MeasurableSet {p : ℝ × ℝ | sweep D η l t a p.1 p.2 =
      Real.exp (-a * (p.1 - l)) * column D η l t p.2} := by
    apply measurableSet_eq_fun (sweep_meas D η l t a)
    exact (Real.continuous_exp.measurable.comp
      (measurable_const.mul (measurable_fst.sub_const _))).mul
        ((column_meas D η l).comp (measurable_const.prodMk measurable_snd))
  apply (Measure.ae_ae_comm (p:=fun r x => sweep D η l t a r x =
    Real.exp (-a * (r-l)) * column D η l t x) hm).mp
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  have hn : 0 ≤ r := l.val_nonneg.trans hr.1.le
  have h := column_semigroup D η (Real.lt_toNNReal_iff_coe_lt.mpr hr.1)
    ((Real.toNNReal_lt_iff_lt_coe hn).mpr hr.2)
  rw [Real.coe_toNNReal _ hn] at h
  filter_upwards [h] with x hx
  rw [← hx]
  simp only [sweep,damp,flow,mul_assoc,integral_const_mul]

theorem damping_space (h : l ≤ t) (a : ℝ) :
    ∀ᵐ x ∂volume,
      IntegrableOn (fun r => sweep D η l t a r x) (Ioc (l:ℝ) (t:ℝ)) ∧
      damp D η l a t x +
        a * (∫ r in Ioc (l:ℝ) (t:ℝ), ∫ y, damp D η l a r y *
          stableKernel D ((t:ℝ)-r) y x) = column D η l t x := by
  filter_upwards [sweep_identity D η l t a] with x hx
  have hc : Continuous (fun r : ℝ =>
      Real.exp (-a * (r-l)) * column D η l t x) := by fun_prop
  constructor
  · exact (hc.integrableOn_Icc (μ:=volume) (a:=(l:ℝ)) (b:=(t:ℝ)) |>.mono_set
      Ioc_subset_Icc_self).congr (EventuallyEq.symm hx)
  change damp D η l a t x + a * (∫ r in Ioc (l:ℝ) (t:ℝ), sweep D η l t a r x) = _
  rw [integral_congr_ae hx]
  exact exp_integral (NNReal.coe_le_coe.mpr h) a (column D η l t x)

end Unified.Theory11.Damping07
#print axioms Unified.Theory11.Damping07.column_semigroup
#print axioms Unified.Theory11.Damping07.sweep_identity
#print axioms Unified.Theory11.Damping07.damping_space
