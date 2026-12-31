import L10A2.Domain

/-! Bounded Borel tests on an entire strip. The strict estimate also holds for zero damping. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal
namespace Unified.Theory11.BandClosure.A2
open Unified Unified.Theory10 Unified.Theory07.Killing
set_option maxHeartbeats 800000

variable {D E : Dom} {q : Pt} {r t B : ℝ} {T : ℝ≥0}
    {φ : ℝ → ℝ} {f g u v b : Pt → ℝ} {M N : Measure Pt}

theorem cut_bt (hf : BTest f) (t : ℝ) : BTest (fun y => f (t,y)) := by
  obtain ⟨h,C,hc⟩ := hf
  exact ⟨h.comp measurable_prodMk_left,C,fun y => hc (t,y)⟩

theorem bint {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {h : α → ℝ} (hh : BTest h) : Integrable h μ := by
  obtain ⟨hm,C,hh'⟩ := hh
  exact (integrable_const C).mono' hm.aestronglyMeasurable (ae_of_all _ hh')

theorem bmul {μ : Measure Pt} (hu : Integrable u μ) (hf : BTest f) :
    Integrable (fun q => u q * f q) μ := by
  obtain ⟨hm,C,hh⟩ := hf
  exact hu.mul_bdd hm.aestronglyMeasurable (ae_of_all _ hh)

theorem comb (hf : BTest f) (hg : BTest g) (a : ℝ) :
    BTest (fun q => f q + a * g q) := by
  obtain ⟨m₁,B₁,h₁⟩ := hf
  obtain ⟨m₂,B₂,h₂⟩ := hg
  refine ⟨m₁.add (m₂.const_mul a),B₁ + ‖a‖ * B₂,fun q => ?_⟩
  refine (norm_add_le _ _).trans (add_le_add (h₁ q) ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (h₂ q) (norm_nonneg _)

theorem back_time (D : Dom) (hr : 0 ≤ r) (T : ℝ≥0) (hf : BTest f) (q : Pt) :
    back D r T f q = ∫ t, test D r t (fun y => f (t,y)) q ∂times T :=
  integral_prod _ (bmul (k_int D hr T q) hf)

theorem back_bt (D : Dom) (hr : 0 ≤ r) (T : ℝ≥0) (hf : BTest f) : BTest (back D r T f) := by
  have hm : Measurable (fun z : Pt × Pt => k D r z.1 z.2 * f z.2) :=
    (k_meas D r).mul (hf.1.comp measurable_snd)
  obtain ⟨B,hb⟩ := hf.2
  refine ⟨(hm.stronglyMeasurable.integral_prod_right' (ν := strip T)).measurable,
    B * (times T).real univ, fun q => ?_⟩
  rw [back_time D hr T hf q]
  exact norm_integral_le_of_norm_le_const (ae_of_all _ fun t =>
    test_bound D hr t q (cut_bt hf t).1 (fun y => hb (t,y)))

theorem back_nn (D : Dom) (r : ℝ) (T : ℝ≥0) (hn : ∀ p, 0 ≤ f p) (q : Pt) :
    0 ≤ back D r T f q :=
  integral_nonneg fun p => mul_nonneg (k_nn _ _ _ _) (hn p)

theorem back_le (h : nested D E) (hr : 0 ≤ r) (T : ℝ≥0) (hf : BTest f)
    (hn : ∀ p, 0 ≤ f p) (q : Pt) :
    back D r T f q ≤ back E r T f q := by
  rw [back_time D hr T hf q, back_time E hr T hf q]
  exact integral_mono (bmul (k_int D hr T q) hf).integral_prod_left
    (bmul (k_int E hr T q) hf).integral_prod_left
      (fun t => test_le h r t (cut_bt hf t) (fun y => hn (t,y)) q)

theorem back_comb (D : Dom) (hr : 0 ≤ r) (T : ℝ≥0) (hf : BTest f) (hg : BTest g) (a : ℝ) :
    back D r T (fun q => f q + a * g q) =
      fun q => back D r T f q + a * back D r T g q := by
  funext q
  unfold back
  have ha (p : Pt) : k D r q p * (f p + a * g p) =
      k D r q p * f p + a * (k D r q p * g p) := by ring
  simp_rw [ha]
  rw [integral_add (bmul (k_int D hr T q) hf)
    ((bmul (k_int D hr T q) hg).const_mul a),integral_const_mul]

def rate (r : ℝ) (T : ℝ≥0) : ℝ := 1 - Real.exp (-r * (T:ℝ))

theorem rate_lt (r : ℝ) (T : ℝ≥0) : rate r T < 1 :=
  sub_lt_self _ (Real.exp_pos _)

theorem rate_nn (hr : 0 ≤ r) (T : ℝ≥0) : 0 ≤ rate r T :=
  sub_nonneg.mpr (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) T.coe_nonneg))

theorem strict_mass (D : Dom) (hr : 0 ≤ r) (T : ℝ≥0) (q : Pt) :
    r * (∫ p, k D r q p ∂strip T) ≤ rate r T := by
  by_cases h : 0 ≤ q.1 ∧ q.1 < (T:ℝ)
  · let w := fun t : ℝ => Real.exp (-r * (t-q.1))
    let J := Ioc q.1 (T:ℝ)
    have hJ : J ⊆ Ioc (0:ℝ) T := Ioc_subset_Ioc_left h.1
    have hi : Integrable (J.indicator w) (times T) := by
      apply Integrable.indicator _ measurableSet_Ioc
      exact (Continuous.integrableOn_Icc (by unfold w; fun_prop)).mono_set Ioc_subset_Icc_self
    have he : (∫ t, J.indicator w t ∂times T) = ∫ t in Ioo q.1 (T:ℝ), w t := by
      rw [integral_indicator (show MeasurableSet J from measurableSet_Ioc),
        setIntegral_congr_set Ioo_ae_eq_Ioc]
      unfold times
      rw [Measure.restrict_restrict_of_subset hJ]
    have hle : (∫ p, k D r q p ∂strip T) ≤ ∫ t, J.indicator w t ∂times T := by
      rw [integral_prod _ (k_int D hr T q)]
      apply integral_mono_ae (k_int D hr T q).integral_prod_left hi
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      by_cases hqt : q.1 < t
      · rw [indicator_of_mem (show t ∈ J from ⟨hqt,ht.2⟩)]
        simp only [k,ite_eq_left (And.intro h.1 hqt),integral_const_mul]
        have hi' := sub_pos.mpr hqt
        refine mul_le_of_le_one_right (Real.exp_pos _).le ?_
        exact (integral_mono (row_int D (t-q.1,q.2) hi')
          (integrable_heatKernel_sub hi' q.2) (row_le D (t-q.1,q.2))).trans_eq
            (integral_heatKernel_sub hi' q.2)
      rw [indicator_of_notMem (show t ∉ J from fun hj => hqt hj.1)]
      simp [k,hqt]
    apply (mul_le_mul_of_nonneg_left hle hr).trans
    rw [he]
    unfold w rate
    rw [Absorption.exp_weight_integral _ h.2.le]
    exact sub_le_sub_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (sub_le_self _ h.1) (neg_nonpos.mpr hr))) _
  have he : k D r q =ᵐ[strip T] 0 := by
    have ht : ∀ᵐ p ∂strip T, p.1 ∈ Ioc (0:ℝ) (T:ℝ) :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [ht] with p hp
    exact ite_eq_right (fun hx : 0 ≤ q.1 ∧ q.1 < p.1 => h ⟨hx.1,hx.2.trans_le hp.2⟩)
  rw [integral_congr_ae he]
  simpa using rate_nn hr T

theorem contract (D : Dom) (hr : 0 ≤ r) (T : ℝ≥0) (q : Pt)
    (hB : ∀ p, ‖f p‖ ≤ B) : r * ‖back D r T f q‖ ≤ rate r T * B := by
  have hn := (norm_nonneg _).trans (hB q)
  have hi := k_int D hr T q
  have h : ‖back D r T f q‖ ≤ ∫ p, k D r q p * B ∂strip T := by
    apply norm_integral_le_of_norm_le (hi.mul_const B)
    filter_upwards with p
    rw [norm_mul,Real.norm_of_nonneg (k_nn _ _ _ _)]
    exact mul_le_mul_of_nonneg_left (hB p) (k_nn _ _ _ _)
  rw [integral_mul_const] at h
  apply (mul_le_mul_of_nonneg_left h hr).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (strict_mass D hr T q) hn

theorem strict_unique (D : Dom) (hr : 0 ≤ r) (T : ℝ≥0) (hf : BTest f)
    (he : ∀ q, f q - r * back D r T f q = 0) : f = 0 := by
  let A := Set.range fun q => ‖f q‖
  let C := sSup A
  have hb : BddAbove A := by
    obtain ⟨B,hB⟩ := hf.2
    exact ⟨B,fun _ ⟨q,hq⟩ => hq ▸ hB q⟩
  have le (q : Pt) : ‖f q‖ ≤ C := le_csSup hb ⟨q,rfl⟩
  have hC : C ≤ rate r T * C := by
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨q,rfl⟩
    have eq : f q = r * back D r T f q := sub_eq_zero.mp (he q)
    calc
      ‖f q‖ = r * ‖back D r T f q‖ := by
        exact (congrArg norm eq).trans (by rw [norm_mul,Real.norm_of_nonneg hr])
      _ ≤ _ := contract D hr T q le
  have hc : C ≤ 0 := by
    by_contra! h
    exact (mul_lt_of_lt_one_left h (rate_lt r T)).not_ge hC
  funext q
  exact norm_le_zero_iff.mp ((le q).trans hc)

end Unified.Theory11.BandClosure.A2
end
