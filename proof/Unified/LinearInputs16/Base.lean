import Unified.Group16Stop.LinearStopRestriction
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Topology
namespace Unified.LinearInputs16
open Unified.Conv Unified.Couple.Lip Unified.Theory10 Unified.Group16Stop
open scoped Unified.Conv

abbrev Plane := ℝ × ℝ
def w (r : ℝ) (p : Plane) := Real.exp (-r * p.1)
def k (r : ℝ) (p : Plane) := ENNReal.ofReal (w r p * heatKernel p.1 p.2)
lemma wm (r : ℝ) : Measurable (w r) := by unfold w; fun_prop
lemma wp (r : ℝ) (p : Plane) : 0 < w r p := Real.exp_pos _
lemma wsub (r : ℝ) (p q : Plane) : w r p = w r (p-q) * w r q := by
  simp only [w,Prod.fst_sub,← Real.exp_add]
  congr 1; ring
lemma w2 (η : ℝ) (p : Plane) : w (η/2) p ^ 2 = w η p := by
  rw [sq,w,w,← Real.exp_add]; congr 1; ring
lemma heatMeas : Measurable (fun p : Plane => heatKernel p.1 p.2) := by
  unfold heatKernel
  exact Measurable.ite (measurableSet_lt measurable_const measurable_fst)
    (by fun_prop) measurable_const
lemma km (r : ℝ) : Measurable (k r) := ((wm r).mul heatMeas).ennreal_ofReal

lemma mass {r : ℝ} (hr : 0 < r) : ∫⁻ p, k r p = ENNReal.ofReal (1/r) := by
  rw [Measure.volume_eq_prod ℝ ℝ,lintegral_prod _ (km r).aemeasurable]
  calc
    _ = ∫⁻ t, (Ioi (0:ℝ)).indicator (fun x => ENNReal.ofReal (Real.exp (-r*x))) t := by
      apply lintegral_congr
      intro t
      by_cases h : 0 < t
      · rw [indicator_of_mem (show t ∈ Ioi (0:ℝ) from h)]
        have hi : Integrable (fun x => heatKernel t x) := by
          simpa only [zero_sub,heatKernel_neg] using integrable_heatKernel_sub h 0
        have he : (∫ x, heatKernel t x) = 1 := by
          simpa only [zero_sub,heatKernel_neg] using integral_heatKernel_sub h 0
        simp only [k,w,ENNReal.ofReal_mul (Real.exp_pos _).le]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun x => heatKernel_nonneg t x)),
          he,ENNReal.ofReal_one,mul_one]
      · rw [indicator_of_notMem (show t ∉ Ioi (0:ℝ) from h)]
        simp [k,heatKernel,h]
    _ = _ := by
      rw [lintegral_indicator measurableSet_Ioi,
        ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr) 0)
          (ae_of_all _ fun _ => (Real.exp_pos _).le),
        integral_exp_mul_Ioi (neg_lt_zero.mpr hr)]
      simp

variable {T : ℝ≥0} {η : ℝ}
lemma time_le (t : ℝ≥0) : Clock.spaceTime t ≤ (volume : Measure Plane) := by
  rw [spaceTime_eq]; exact Measure.restrict_le_self

lemma row (p : Plane) {r : ℝ} (hr : 0 < r) :
    (∫⁻ q, k r (p-q) ∂Clock.spaceTime T) ≤ ENNReal.ofReal (1/r) := by
  exact (lintegral_mono' (time_le T) le_rfl).trans_eq
    ((((volume : Measure Plane).measurePreserving_sub_left p).lintegral_comp (km r)).trans (mass hr))

lemma col (q : Plane) {r : ℝ} (hr : 0 < r) :
    (∫⁻ p, k r (p-q) ∂Clock.spaceTime T) ≤ ENNReal.ofReal (1/r) := by
  exact (lintegral_mono' (time_le T) le_rfl).trans_eq
    (((measurePreserving_sub_right (volume : Measure Plane) q).lintegral_comp (km r)).trans (mass hr))

lemma halfSq (x : ℝ≥0∞) : (x ^ (1/2 : ℝ)) ^ 2 = x := by
  rw [← ENNReal.rpow_mul_natCast]; norm_num

lemma cauchy {μ : Measure Plane} {f g : Plane → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ q, f q * g q ∂μ)^2 ≤ (∫⁻ q, f q ∂μ) * ∫⁻ q, f q * g q ^ 2 ∂μ := by
  let a := fun q => f q ^ (1/2:ℝ)
  have ha : Measurable a := hf.pow_const _
  have hh := pow_le_pow_left₀ zero_le (ENNReal.lintegral_mul_le_Lp_mul_Lq μ
    Real.HolderConjugate.two_two ha.aemeasurable (ha.mul hg).aemeasurable) 2
  have hh' (q) : a q * (a q * g q) = f q * g q := by rw [← mul_assoc,← sq]; exact congrArg (· * g q) (halfSq _)
  simp only [Pi.mul_apply,hh',mul_pow,halfSq,ENNReal.rpow_ofNat,a] at hh
  exact hh

lemma schur {r : ℝ} (hr : 0 < r) {g : Plane → ℝ≥0∞} (hg : Measurable g)
    (f : Plane → ℝ≥0∞) (h : ∀ᵐ p ∂Clock.spaceTime T,
      f p ≤ ∫⁻ q, k r (p-q) * g q ∂Clock.spaceTime T) :
    (∫⁻ p, f p ^ 2 ∂Clock.spaceTime T) ≤ ENNReal.ofReal (1/r) ^ 2 *
      ∫⁻ q, g q ^ 2 ∂Clock.spaceTime T := by
  have : SFinite (Clock.spaceTime T) := by unfold Clock.spaceTime; infer_instance
  have hm : Measurable (Function.uncurry (fun p q : Plane => k r (p-q) * g q ^ 2)) :=
    ((km r).comp (measurable_fst.sub measurable_snd)).mul ((hg.comp measurable_snd).pow_const _)
  let R := ENNReal.ofReal (1/r)
  rw [sq,mul_assoc]
  refine le_trans (b := R * ∫⁻ p, ∫⁻ q, k r (p-q) * g q ^ 2 ∂Clock.spaceTime T ∂Clock.spaceTime T) ?_ ?_
  · rw [← lintegral_const_mul' _ _ (show R ≠ ∞ from ENNReal.ofReal_ne_top)]
    apply lintegral_mono_ae
    filter_upwards [h] with p hp
    exact (pow_le_pow_left₀ zero_le hp 2).trans
      ((cauchy ((km r).comp (measurable_const.sub measurable_id)) hg).trans
        (mul_le_mul_of_nonneg_right (row p hr) zero_le))
  · apply mul_le_mul_of_nonneg_left _ zero_le
    rw [lintegral_lintegral_swap hm.aemeasurable,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro q
    dsimp only
    rw [lintegral_mul_const _ (show Measurable (fun x : Plane => k r (x-q)) from (km r).comp (measurable_id.sub measurable_const))]
    exact mul_le_mul_of_nonneg_right (col q hr) zero_le

def cost (T : ℝ≥0) (η : ℝ) (f : Plane → ℝ) :=
  ∫⁻ p, ‖w (η/2) p * f p‖ₑ ^ 2 ∂Clock.spaceTime T

lemma cost_eq (T : ℝ≥0) (η : ℝ) (f : Plane → ℝ) :
    cost T η f = ∫⁻ p, ENNReal.ofReal (w η p) * ‖f p‖ₑ ^ 2 ∂Clock.spaceTime T := by
  apply lintegral_congr
  intro p
  rw [eNorm_mul,mul_pow,← ofReal_norm,Real.norm_of_nonneg (wp _ _).le,
    ← ENNReal.ofReal_pow (wp _ _).le,w2]

lemma cost_congr {f g : Plane → ℝ} (he : f =ᵐ[Clock.spaceTime T] g) (η : ℝ) :
    cost T η f = cost T η g := by
  apply lintegral_congr_ae
  filter_upwards [he] with p h using by simp only [h]

lemma cost_finite {f : Plane → ℝ} (hf : MemLp f 2 (Clock.spaceTime T)) (hη : 0 < η) :
    cost T η f ≠ ∞ := by
  rw [cost_eq]
  have h : eLpNorm f 2 (Clock.spaceTime T) ^ 2 = ∫⁻ p, ‖f p‖ₑ ^ 2 ∂Clock.spaceTime T := by
    simpa using eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero hf.aestronglyMeasurable
  apply ne_top_of_le_ne_top (ENNReal.pow_ne_top (n:=2) hf.eLpNorm_lt_top.ne)
  rw [h,spaceTime_eq]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst)] with p hp
  have hw : w η p ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hp.1.le)
  exact mul_le_of_le_one_left zero_le (by simpa using ENNReal.ofReal_le_ofReal hw)

lemma cost_lower (T : ℝ≥0) (f : Plane → ℝ) (hη : 0 < η) :
    (∫⁻ p, ‖f p‖ₑ ^ 2 ∂Clock.spaceTime T) ≤ ENNReal.ofReal (Real.exp (η*T)) * cost T η f := by
  rw [cost_eq,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,spaceTime_eq]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst)] with p hp
  rw [← mul_assoc,← ENNReal.ofReal_mul (Real.exp_pos _).le,w,← Real.exp_add]
  apply le_mul_of_one_le_left zero_le
  rw [ENNReal.one_le_ofReal,Real.one_le_exp_iff]
  nlinarith [hp.2]

lemma cost_mem {f : Plane → ℝ} (hf : Measurable f) (hc : cost T η f ≠ ∞) (hη : 0 < η) :
    MemLp f 2 (Clock.spaceTime T) := by
  have h := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc) (cost_lower T f hη)
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) hf.aestronglyMeasurable]
  simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat] using lt_top_iff_ne_top.mpr h

end Unified.LinearInputs16

