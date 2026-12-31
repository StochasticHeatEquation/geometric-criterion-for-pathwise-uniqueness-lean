import Unified.ResolveSourceDom
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Resolve
open Shift Occup

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a j q r : ℝ} {ξ : Ω → State}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {T : ℝ≥0}


theorem price_integrable (h : RandomPaths P F a ξ X u) (ha : 1 ≤ a)
    (hj : 1 ≤ j) (hjq : j ≤ q) (hb : UniformMoments P u q) (f : Probe)
    {t : ℝ≥0} (ht : (t:ℝ) < r) :
    Integrable (Function.uncurry (fun s : ℝ => price u a j f r s.toNNReal))
      ((times t).prod P) := by
  obtain ⟨w,hw,hi,hw0,hw'⟩ := Source.band f ha (sub_pos.mpr ht) (sub_le_self r t.2)
  have hd := Source.dom h hj hjq hb t hw hi hw0
  have hm := f.flow_cont.measurable.comp (show Measurable
    (fun p : (ℝ × Ω) × ℝ => (r-(p.1.1.toNNReal : ℝ),p.2)) by fun_prop)
  have hfull := hd.mono_nonneg (((hm.pow_const a).mul
    ((Source.meas_field h).pow_const j)).aestronglyMeasurable)
    (ae_of_all _ fun _ => mul_nonneg (Real.rpow_nonneg ((f.flow _).pos _) _)
      (Real.rpow_nonneg (NNReal.coe_nonneg _) _))
  refine (hfull ?_).integral_prod_left
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc))] with p hp
  exact mul_le_mul_of_nonneg_right (hw' _ ⟨sub_le_sub_left
    (NNReal.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr hp.2)) _,sub_le_self _ (NNReal.coe_nonneg _)⟩ _)
    (Real.rpow_nonneg (NNReal.coe_nonneg _) _)

namespace Source
def density (X : Paths.Process Ω) (u : Paths.Field Ω) (a j : ℝ) (f : Probe) (s r : ℝ)
    (z : Ω × ℝ) := (f.flow r).test (X s.toNNReal z.1) *
      ((f.flow r).f z.2 ^ a * (u s.toNNReal z.1 z.2 : ℝ)^j)

omit [IsProbabilityMeasure P] in
theorem meas (h : RandomPaths P F a ξ X u) (j : ℝ) (f : Probe) (s r : ℝ) :
    Measurable (density X u a j f s r) := by
  have hx := (f.flow r).measurable.comp ((h.adapted s.toNNReal).mono (F.le _) le_rfl)
  have hu := (meas_field h).comp (show Measurable (fun z : Ω × ℝ => ((s,z.1),z.2)) by fun_prop)
  exact (hx.comp measurable_fst).mul (((((f.flow r).f.continuous.measurable).comp
    measurable_snd).pow_const a).mul (hu.pow_const j))

omit m in
lemma density_le {w : ℝ → ℝ} {f : Probe} (hw : ∀ x, (f.flow r).f x ^ a ≤ w x)
    (s : ℝ) (z : Ω × ℝ) : ‖density X u a j f s r z‖ ≤ w z.2 * (u s.toNNReal z.1 z.2 : ℝ)^j := by
  have hn := Real.rpow_nonneg (NNReal.coe_nonneg (u s.toNNReal z.1 z.2)) j
  have hk := mul_nonneg (Real.rpow_nonneg ((f.flow r).pos z.2) a) hn
  rw [density,Real.norm_of_nonneg (mul_nonneg ((f.flow r).positive _) hk)]
  exact (mul_le_of_le_one_left hk ((f.flow r).bound _)).trans
    (mul_le_mul_of_nonneg_right (hw _) hn)

lemma source_eq (h : RandomPaths P F a ξ X u) {s : ℝ} {w : ℝ → ℝ} {f : Probe}
    (hw : ∀ x, (f.flow r).f x ^ a ≤ w x)
    (hi : Integrable (fun z : Ω × ℝ => w z.2 * (u s.toNNReal z.1 z.2 : ℝ)^j) (P.prod volume)) :
    source P X u a j f s r = ∫ z, density X u a j f s r z ∂P.prod volume := by
  have hd := hi.mono' (meas h j f s r).aestronglyMeasurable (ae_of_all _ (density_le hw s))
  rw [integral_prod _ hd]
  simp only [source,density,price,add_sub_cancel_left,integral_const_mul]

end Source
open Source

theorem source_majorant (h : RandomPaths P F a ξ X u) (ha : 1 ≤ a)
    (hj : 1 ≤ j) (hjq : j ≤ q) (hb : UniformMoments P u q) (f : Probe) :
    ∀ U > 0, ∀ d > 0, ∀ b > d, ∃ H : ℝ → ℝ, IntegrableOn H (Ioc 0 U) ∧
      ∀ᵐ s ∂volume.restrict (Ioc 0 U), ∀ r ∈ Icc d b, |source P X u a j f s r| ≤ H s := by
  intro U hU d hd b hb'
  obtain ⟨w,hw,hi,hw0,hw'⟩ := band f ha hd hb'.le
  have hdom := sections h hj hjq hb U.toNNReal hw hi hw0
  rw [times,Real.coe_toNNReal U hU.le] at hdom
  refine ⟨_,hdom.integral_prod_left,?_⟩
  filter_upwards [hdom.prod_right_ae] with s hs
  intro r hr
  rw [source_eq h (hw' r hr) hs,← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le hs (ae_of_all _ (density_le (hw' r hr) s))

private lemma source_cont_band (h : RandomPaths P F a ξ X u) (ha : 1 ≤ a)
    (hj : 1 ≤ j) (hjq : j ≤ q) (hb : UniformMoments P u q) (f : Probe)
    (T : ℝ≥0) {d b : ℝ} (hd : 0 < d) (hdb : d ≤ b) :
    ∀ᵐ s ∂times T, ∀ r ∈ Ioo d b, ContinuousAt (source P X u a j f s) r := by
  obtain ⟨w,hw,hi,hw0,hw'⟩ := band f ha hd hdb
  filter_upwards [(sections h hj hjq hb T hw hi hw0).prod_right_ae] with s hs
  intro r hr
  have hmem : ∀ᶠ v in 𝓝 r, v ∈ Icc d b := Icc_mem_nhds hr.1 hr.2
  have hc : ContinuousAt (fun v => ∫ z, density X u a j f s v z ∂P.prod volume) r := by
    refine continuousAt_of_dominated (Eventually.of_forall fun v =>
      (meas h j f s v).aestronglyMeasurable)
      (hmem.mono fun v hv => ae_of_all _ (density_le (hw' v hv) s)) hs ?_
    filter_upwards with z
    have hc' := f.flow_cont.comp (show Continuous (fun v : ℝ => (v,z.2)) by fun_prop)
    exact (f.flow_test_cont (X s.toNNReal z.1)).continuousAt.mul
      ((hc'.rpow_const (fun _ => Or.inr (zero_le_one.trans ha))).continuousAt.mul continuousAt_const)
  exact hc.congr (hmem.mono fun v hv => (source_eq h (hw' v hv) hs).symm)

theorem source_continuous (h : RandomPaths P F a ξ X u) (ha : 1 ≤ a)
    (hj : 1 ≤ j) (hjq : j ≤ q) (hb : UniformMoments P u q) (f : Probe) :
    ∀ᵐ s : ℝ ∂volume.restrict (Ioi 0), ContinuousOn (source P X u a j f s) (Ioi 0) := by
  have hgood (n : ℕ) := source_cont_band h ha hj hjq hb f (n+1)
    (show 0 < ((n:ℝ)+1)⁻¹ by positivity)
    (show ((n:ℝ)+1)⁻¹ ≤ (n:ℝ)+1 from (inv_le_one_of_one_le₀ (by simp)).trans (by simp))
  simp only [times,NNReal.coe_add,NNReal.coe_natCast,NNReal.coe_one,
    ae_restrict_iff' measurableSet_Ioc] at hgood
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [ae_all_iff.mpr hgood] with s hs
  intro hs0 r hr
  change 0 < r at hr
  obtain ⟨n,hn⟩ := exists_nat_gt (max s (max r r⁻¹))
  obtain ⟨hsn,hrn,hin⟩ := (show s < n ∧ r < n ∧ r⁻¹ < n by simpa using hn)
  exact (hs n ⟨hs0,by linarith⟩ r ⟨(inv_lt_comm₀ (by positivity) hr).mpr
    (by linarith),by linarith⟩).continuousWithinAt

end Unified.Resolve
#print axioms Unified.Resolve.source_continuous
#print axioms Unified.Resolve.source_majorant
#print axioms Unified.Resolve.price_integrable
