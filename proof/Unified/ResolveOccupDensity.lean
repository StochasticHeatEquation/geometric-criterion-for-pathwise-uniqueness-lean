import Unified.ResolveOccupBase
import Unified.RegularTrace

/-! Transfer the time-integrated density estimate to the occupation measure.
The density identity is used under the space-time integral only. -/
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Resolve
open Unified.Shift Occup

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {α : ℝ} {ξ : Ω → State}
    {X : Paths.Process Ω} {u : Paths.Field Ω}
    {T : ℝ≥0} {q r j : ℝ} {C : ℝ≥0∞}

lemma Occup.trace (h : RandomPaths P F α ξ X u) (hf : Fixed X P) (T : ℝ≥0) :
    ∀ᵐ x : ℝ ∂volume, ∀ᵐ s ∂times T, ∀ᵐ ω ∂P,
      value (X s.toNNReal ω) x = (u s.toNNReal ω x : ℝ) := by
  have ht : TypicalDelay P X := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact hf _ (Real.toNNReal_pos.mpr hs)
  have ha := Regular.trace_profile h ht
  rw [Measure.volume_eq_prod] at ha
  filter_upwards [Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae ha)] with x hx
  filter_upwards [ae_restrict_of_ae hx,ae_restrict_mem measurableSet_Ioc] with s hs hst
  filter_upwards [hs hst.1] with ω hw
  exact congrArg NNReal.toReal hw.2.symm

private lemma envelope_at (h : RandomPaths P F α ξ X u)
    (hr : 0 ≤ r) (hq : 1 ≤ q) {x : ℝ}
    (he : ∀ᵐ s ∂times T, ∀ᵐ ω ∂P, value (X s.toNNReal ω) x = (u s.toNNReal ω x : ℝ))
    (hb : (∫⁻ s in Ioc (0:ℝ) (T:ℝ), ∫⁻ ω, (u s.toNNReal ω x : ℝ≥0∞)^q ∂P) ≤ C) :
    (∫⁻ μ, ENNReal.ofReal (1+value μ x ^ q) ∂occupation P X T r) ≤ (T:ℝ≥0∞)+C := by
  have hm : Measurable (fun μ => ENNReal.ofReal (1+value μ x ^ q)) :=
    ((measurable_const (a:=(1:ℝ))).add ((meas_at x).pow_const q)).ennreal_ofReal
  have hm' : Measurable (fun z => ENNReal.ofReal (1+value (Occup.read P X z) x ^ q)) := hm.comp (meas_read h)
  rw [occupation,lintegral_map hm (meas_read h),weighted,
    lintegral_withDensity_eq_lintegral_mul _ (meas_weight r) hm']
  have hW : ∀ᵐ z ∂joint P T, weight r z ≤ 1 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem measurableSet_Ioc)] with z hz
    exact ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) hz.1.le))
  refine le_trans (b:=∫⁻ z, ENNReal.ofReal (1+value (Occup.read P X z) x ^ q) ∂joint P T)
    (lintegral_mono_ae (hW.mono fun z hz => mul_le_of_le_one_left' hz)) ?_
  rw [joint,lintegral_prod _ hm'.aemeasurable]
  refine le_trans (b:=∫⁻ s, (1 + ∫⁻ ω, (u s.toNNReal ω x : ℝ≥0∞)^q ∂P) ∂times T)
    (lintegral_mono_ae ?_) ?_
  · filter_upwards [he] with s hs
    have heq : (∫⁻ ω, (1:ℝ≥0∞) + (u s.toNNReal ω x : ℝ≥0∞)^q ∂P) =
        1 + ∫⁻ ω, (u s.toNNReal ω x : ℝ≥0∞)^q ∂P := by
      rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]
    rw [← heq]
    apply lintegral_mono_ae
    filter_upwards [hs,(version_spec h).2] with ω hw hy
    dsimp only [Occup.read]
    rw [← hy,hw,ENNReal.ofReal_add zero_le_one (by positivity),ENNReal.ofReal_one,
      ← ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg _) (zero_le_one.trans hq),
      ENNReal.ofReal_coe_nnreal]
  rw [lintegral_add_left measurable_const,times,setLIntegral_const,one_mul,Real.volume_Ioc,
    sub_zero,ENNReal.ofReal_coe_nnreal]
  exact add_le_add_right hb _

theorem occupation_envelope (h : RandomPaths P F α ξ X u) (hf : Fixed X P)
    (hr : 0 ≤ r) (hq : 1 ≤ q) (hC : C < ∞)
    (hb : ∀ᵐ x : ℝ ∂volume,
      (∫⁻ s in Ioc (0:ℝ) (T:ℝ), ∫⁻ ω, (u s.toNNReal ω x : ℝ≥0∞)^q ∂P) ≤ C) :
    Envelope (occupation P X T r) q ((T:ℝ)+C.toReal) := by
  refine ⟨occupation_regular h hf _ _,by positivity,?_⟩
  filter_upwards [Occup.trace h hf T,hb] with x he hx
  have hi := envelope_at h hr hq he hx
  have hm : Measurable (fun μ => 1+value μ x ^ q) :=
    (measurable_const (a:=(1:ℝ))).add ((meas_at x).pow_const q)
  have hn (μ) : 0 ≤ 1+value μ x ^ q :=
    add_nonneg zero_le_one (Real.rpow_nonneg (val_nonneg _ _) _)
  have ht : (T:ℝ≥0∞)+C ≠ ∞ := by finiteness
  refine ⟨⟨hm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal (ae_of_all _ hn)).mpr
    (hi.trans_lt (lt_top_iff_ne_top.mpr ht))⟩,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hn) hm.aestronglyMeasurable]
  simpa only [ENNReal.toReal_add ENNReal.coe_ne_top hC.ne,ENNReal.coe_toReal] using
    ENNReal.toReal_mono ht hi

end Unified.Resolve
