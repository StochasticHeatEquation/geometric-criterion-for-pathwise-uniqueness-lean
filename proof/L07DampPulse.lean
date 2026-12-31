import L07DampClock
import L43.Profile
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal
namespace Unified.Theory11.Damping07
open Unified Unified.Theory10 Unified.LinearInputs16 SHEUnified.R2
set_option maxHeartbeats 380000

variable {D : Option (ℝ × ℝ)} {l s t : ℝ≥0} {f : ℝ → ℝ} {C a : ℝ}


variable (D : Option (ℝ × ℝ)) (η : FiniteMeasure ℝ)


/-- Column on the exact clock in L43. -/
theorem pulse_field (l T : ℝ≥0) :
    ⇑(BandClosure.pulse (stableHeat D) T (l:WithTop ℝ≥0) η) =ᵐ[Clock.spaceTime T]
      field D η l 0 := by
  let K := fun q : ℝ × ℝ => stableKernel D q.1 q.2
  have hk : Measurable (Function.uncurry K) := stableKernel_joint D
  have h := BandClosure.pulse_eq (stableHeat D) K hk (stable_heat_kernel D) T
    (l:WithTop ℝ≥0) η
  filter_upwards [h] with p hp
  rw [hp]
  simp only [WithTop.coe_lt_coe,Real.lt_toNNReal_iff_coe_lt,BandClosure.impulse,
    BandClosure.spread,K,show (l:WithTop ℝ≥0).untopA = l from rfl,field,damp,column,neg_zero,zero_mul,
    Real.exp_zero,one_mul]

theorem free_column (l : ℝ≥0) (p : ℝ × ℝ) :
    BandClosure.impulse BandClosure.freeK (l:WithTop ℝ≥0) η p =
      column none η l p.1 p.2 := by
  unfold BandClosure.impulse BandClosure.spread BandClosure.freeK column
  apply integral_congr_ae
  filter_upwards with y
  simp only [stableKernel,show (l:WithTop ℝ≥0).untopA = l from rfl]
  rw [← neg_sub y p.2,heatKernel_neg]

theorem killed_column (I : ℝ × ℝ) (l : ℝ≥0) (p : ℝ × ℝ) :
    BandClosure.impulse ((openInterval I).density canonicalWiener) (l:WithTop ℝ≥0) η p =
      column (some I) η l p.1 p.2 := by
  simp only [BandClosure.impulse,BandClosure.spread,show (l:WithTop ℝ≥0).untopA = l from rfl,column,stableKernel]

lemma cutoff_ae (t : ℝ≥0) : ∀ᵐ q ∂Clock.spaceTime t, q.1 < (t:ℝ) := by
  rw [Clock.spaceTime,← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_fst measurable_const)).mpr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  exact ae_of_all _ (fun _ => hr.2)

/-- Absolute integrability against both the physical source clock and the
    terminal spatial variable, without a bound on the initial mass. -/
theorem propagated_int (l t : ℝ≥0) (ha : 0 ≤ a) :
    Integrable (fun p : (ℝ × ℝ) × ℝ =>
      field D η l a p.1 * stableKernel D ((t:ℝ)-p.1.1) p.1.2 p.2)
        ((Clock.spaceTime t).prod volume) := by
  have hm (E : Option (ℝ × ℝ)) :
      Measurable (fun p : (ℝ × ℝ) × ℝ =>
        field D η l a p.1 * stableKernel E ((t:ℝ)-p.1.1) p.1.2 p.2) :=
    ((field_meas D η l a).comp measurable_fst).mul ((stableKernel_joint E).comp
      (((measurable_const.sub measurable_fst.fst).prodMk measurable_fst.snd).prodMk measurable_snd))
  have hh : Integrable (fun p : (ℝ × ℝ) × ℝ =>
      field D η l a p.1 * heatKernel ((t:ℝ)-p.1.1) (p.1.2-p.2))
      ((Clock.spaceTime t).prod volume) := by
    have hj := hm none
    simp only [stableKernel] at hj
    rw [integrable_prod_iff hj.aestronglyMeasurable]
    constructor
    · filter_upwards [cutoff_ae t] with p hp
      exact (integrable_heatKernel_sub (sub_pos.mpr hp) p.2).const_mul (field D η l a p)
    refine (field_int D η l t ha).norm.congr ?_
    filter_upwards [cutoff_ae t] with p hp
    simp only [norm_mul,Real.norm_of_nonneg (heatKernel_nonneg _ _),integral_const_mul,
      integral_heatKernel_sub (sub_pos.mpr hp),mul_one]
  refine hh.mono (hm D).aestronglyMeasurable (ae_of_all _ fun p => ?_)
  simp only [norm_mul,Real.norm_of_nonneg (kt_bound D _ _ _).1,
    Real.norm_of_nonneg (heatKernel_nonneg _ _)]
  exact mul_le_mul_of_nonneg_left (kt_bound D _ _ _).2 (norm_nonneg _)

def action (l : ℝ≥0) (a : ℝ) (p : ℝ × ℝ) :=
  ∫ q, field D η l a q * stableKernel D (p.1-q.1) q.2 p.2 ∂Clock.spaceTime p.1.toNNReal

lemma action_meas (l : ℝ≥0) (a : ℝ) : Measurable (action D η l a) := by
  have hm : Measurable (fun p : (ℝ × ℝ) × ℝ × ℝ =>
      field D η l a p.2 * stableKernel D (p.1.1-p.2.1) p.2.2 p.1.2) :=
    ((field_meas D η l a).comp measurable_snd).mul ((stableKernel_joint D).comp
      (((measurable_fst.fst.sub measurable_snd.fst).prodMk measurable_snd.snd).prodMk
        measurable_fst.snd))
  have hs : MeasurableSet {p : (ℝ × ℝ) × ℝ × ℝ |
      p.2.1 ∈ Ioc (0:ℝ) (p.1.1.toNNReal:ℝ)} :=
    (measurableSet_lt (measurable_const (a:=(0:ℝ))) (show Measurable (fun p : (ℝ × ℝ) × ℝ × ℝ => p.2.1) from measurable_snd.fst)).inter
      (measurableSet_le measurable_snd.fst
        (NNReal.continuous_coe.measurable.comp measurable_fst.fst.real_toNNReal))
  unfold action
  simp_rw [Conv.spaceTime_eq,← integral_indicator (measurableSet_Ioc.preimage measurable_fst)]
  exact ((hm.indicator hs).stronglyMeasurable.integral_prod_right'
    (ν:=(volume : Measure (ℝ × ℝ)))).measurable

theorem damping_at (l t : ℝ≥0) (ha : 0 ≤ a) :
    ∀ᵐ x ∂volume, field D η l a (t,x) + a * action D η l a (t,x) =
      field D η l 0 (t,x) := by
  have hh : ∀ᵐ x ∂volume, l < t →
      damp D η l a t x + a * (∫ r in Ioc (l:ℝ) (t:ℝ),
        ∫ y, damp D η l a r y * stableKernel D ((t:ℝ)-r) y x) = column D η l t x := by
    by_cases h : l < t
    · exact (damping_space D η h.le a).mono fun x hx _ => hx.2
    exact ae_of_all _ fun x ht => (h ht).elim
  let _ : SFinite (Clock.spaceTime t) := by unfold Clock.spaceTime; infer_instance
  filter_upwards [(propagated_int D η l t ha).prod_left_ae,hh] with x hx hhx
  have hq : action D η l a (t,x) =
      ∫ r in Ioc (l:ℝ) (t:ℝ), ∫ y, damp D η l a r y * stableKernel D ((t:ℝ)-r) y x := by
    unfold action
    rw [Real.toNNReal_coe]
    exact restrict_clock D η l t a (fun q => stableKernel D ((t:ℝ)-q.1) q.2 x) hx
  rw [hq]
  by_cases h : l < t
  · have e := NNReal.coe_lt_coe.mpr h
    simp only [field,ite_eq_left e]
    rw [hhx h]
    simp only [damp,neg_zero,zero_mul,Real.exp_zero,one_mul]
  · have e := not_lt.mp h
    have he := NNReal.coe_le_coe.mpr e
    simp [field,not_lt.mpr he]

theorem pulse_damping (l T : ℝ≥0) (ha : 0 ≤ a) :
    ∀ᵐ p ∂Clock.spaceTime T, field D η l a p + a * action D η l a p =
      BandClosure.pulse (stableHeat D) T (l:WithTop ℝ≥0) η p := by
  have he : (fun p => field D η l a p + a * action D η l a p) =ᵐ[Clock.spaceTime T]
      field D η l 0 := by
    rw [Clock.spaceTime]
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
      ((field_meas D η l a).add (measurable_const.mul (action_meas D η l a)))
      (field_meas D η l 0))).mpr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have ht := damping_at D η l r.toNNReal ha
    rwa [Real.coe_toNNReal _ hr.1.le] at ht
  exact he.trans (pulse_field D η l T).symm

end Unified.Theory11.Damping07
#print axioms Unified.Theory11.Damping07.propagated_int
#print axioms Unified.Theory11.Damping07.pulse_field
#print axioms Unified.Theory11.Damping07.damping_at
#print axioms Unified.Theory11.Damping07.pulse_damping
