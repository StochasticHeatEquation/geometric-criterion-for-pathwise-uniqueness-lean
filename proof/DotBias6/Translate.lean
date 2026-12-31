import DotBias6.Oscillation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open MeasureTheory ProbabilityTheory Set Filter Topology Real
open Unified.Local16 Unified.Local16.Bias
open scoped NNReal ENNReal
noncomputable section
namespace DotBias6

theorem translate_mono {f : ℝ → ℝ} {E v : ℝ}
    (hm : Monotone f) (hn : ∀ t, 0 ≤ f t) (hu : ∀ t, f t ≤ E)
    (hv : 0 ≤ v) (a b : ℝ) :
    (∫ t in a..b, f (t+v) - f t) ≤ v * E := by
  have hi (s t) : IntervalIntegrable f volume s t := hm.intervalIntegrable
  have hj : Monotone (fun t => f (t+v)) :=
    fun _ _ h => hm (add_le_add h le_rfl)
  have h₁ := intervalIntegral.integral_add_adjacent_intervals (hi a b) (hi b (b+v))
  have h₂ := intervalIntegral.integral_add_adjacent_intervals (hi a (a+v)) (hi (a+v) (b+v))
  have h₃ := intervalIntegral.integral_nonneg_of_forall (μ := volume)
    (show a ≤ a+v from le_add_of_nonneg_right hv) hn
  have h₄ := intervalIntegral.integral_mono_on
    (show b ≤ b+v from le_add_of_nonneg_right hv) (hi b (b+v))
    (intervalIntegrable_const (c := E)) (fun t _ => hu t)
  rw [intervalIntegral.integral_const,smul_eq_mul,add_sub_cancel_left] at h₄
  rw [intervalIntegral.integral_sub hj.intervalIntegrable hm.intervalIntegrable,
    intervalIntegral.integral_comp_add_right f v]
  linarith

theorem integrated_price {f : ℝ → ℝ} {g : ℝ → ℝ≥0∞} {E v d p : ℝ}
    (hm : Monotone f) (hn : ∀ t, 0 ≤ f t) (hu : ∀ t, f t ≤ E)
    (hv : 0 ≤ v) (hd : 0 ≤ d) (hp : 0 < p)
    (hg : ∀ t ∈ Icc (5/4:ℝ) (3/2), g t ≤ ENNReal.ofReal ((f (t+v) - f t) / p + d)) :
    (∫⁻ t in Ioc (5/4:ℝ) (3/2), g t) ≤ ENNReal.ofReal (v * E / p + d/4) := by
  let a : ℝ := 5/4
  let b : ℝ := 3/2
  have hab : a ≤ b := by norm_num [a,b]
  let U := fun t => (f (t+v) - f t) / p + d
  have hj : Monotone (fun t => f (t+v)) := fun _ _ h => hm (add_le_add h le_rfl)
  have hi : IntervalIntegrable f volume a b := hm.intervalIntegrable
  have hs : IntervalIntegrable (fun t => f (t+v) - f t) volume a b :=
    hj.intervalIntegrable.sub hi
  have hu' : IntervalIntegrable U volume a b :=
    (hs.div_const p).add intervalIntegrable_const
  have hnn : ∀ t, 0 ≤ U t := fun t => add_nonneg
    (div_nonneg (sub_nonneg.mpr (hm (le_add_of_nonneg_right hv))) hp.le) hd
  have hle : (∫ t in a..b, U t) ≤ v * E / p + d/4 := by
    unfold U
    rw [intervalIntegral.integral_add (hs.div_const p) intervalIntegrable_const,
      intervalIntegral.integral_div, intervalIntegral.integral_const,smul_eq_mul]
    refine add_le_add (div_le_div_of_nonneg_right (translate_mono hm hn hu hv a b) hp.le) ?_
    exact le_of_eq (by unfold a b; ring)
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal hle)
  rw [intervalIntegral.integral_of_le hab,ofReal_integral_eq_lintegral_ofReal hu'.1
    (ae_of_all _ hnn)]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact hg t (Ioc_subset_Icc_self ht)

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
  {Z : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {θ : Ω → WithTop ℝ≥0} {E : ℝ}

def oscAverage (Q : Measure Ω) (Z : ℝ≥0 → Ω → ℝ) (c v : ℝ) :=
  ∫⁻ t in Ioc (5/4:ℝ) (3/2), Q (osc Z (t+c).toNNReal (t+c+v).toNNReal (log 2))

theorem translated_log_osc
    (hm : Martingale Z F P) (hn : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Z t ω)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => Z t ω)) (h0 : ∀ᵐ ω ∂P, Z 0 ω = 1)
    (hθ : IsStoppingTime F θ) (hT : ∀ ω, θ ω ≤ (T : WithTop ℝ≥0))
    (he : EntropyThrough (law P Z T) F Z θ E)
    {v c : ℝ} (hv : 0 ≤ v) (hcT : ∀ t ∈ Icc (5/4:ℝ) (3/2), t+c+v ≤ (T:ℝ)) :
    let Q := law P Z T
    oscAverage Q Z c v ≤ ENNReal.ofReal
      (v * E / price (log 2 / 2) + Q.real {ω | θ ω < (T : WithTop ℝ≥0)} / 4) := by
  intro Q
  letI : IsProbabilityMeasure Q := probability hm hn h0 T
  have h := entropy_curve hm hn hc h0 hθ hT he
  let f := fun t : ℝ => H Q Z θ (t+c).toNNReal
  have hf : Monotone f := fun _ _ h' => h.1 (Real.toNNReal_mono (add_le_add h' le_rfl))
  have hw : 0 < log 2 / 2 := half_pos (Real.log_pos (by norm_num))
  unfold oscAverage
  refine integrated_price hf (fun t => (h.2 _).1) (fun t => (h.2 _).2.1) hv
    measureReal_nonneg (price_pos hw) ?_
  intro t ht
  have hle := Real.toNNReal_mono (show t+c ≤ t+c+v from le_add_of_nonneg_right hv)
  have hb := Real.toNNReal_le_iff_le_coe.mpr (hcT t ht)
  have h₁ := osc_price hm hn hc h0 hθ hT he hle hb hw
  rw [show 2 * (log 2 / 2) = log 2 by ring] at h₁
  unfold f
  rw [show t+v+c = t+c+v by ring]
  exact (ofReal_measureReal (measure_ne_top Q _)).symm.trans_le (ENNReal.ofReal_le_ofReal h₁)

#print axioms translate_mono
#print axioms translated_log_osc
end DotBias6
