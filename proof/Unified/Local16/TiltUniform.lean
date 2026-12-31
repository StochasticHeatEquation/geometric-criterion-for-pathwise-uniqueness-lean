import Unified.Local16.TiltAbsorb

/-! 4fc7a0a2, short-spatial-control-proof, v2 lines 74–89.
The upper bound contains no horizon, cutoff height or mark cutoff. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace Unified.Local16.Control

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P] {c : Control a} {l : ℝ}
  {D : MarkedPRM a P F} {u : Paths.Field Ω} {X : Paths.Process Ω} {μ : FiniteMeasure ℝ}
  {I Z : ℝ≥0 → Ω → ℝ} {Q : ℝ≥0 → Measure Ω} {T : ℝ≥0}

open Unified.Conv Volterra SheTheorem

open Unified.BridgeScale Unified.Tail
variable {d : ℝ}

def rawNorm (d : ℝ) (u : Paths.Field Ω) (T : ℝ≥0) (ω : Ω) :=
  eLpNorm (fun p : Plane => Weighted.w d p * (u p.1.toNNReal ω p.2 : ℝ)) 2 (Clock.spaceTime T)

theorem decay_lower (c : Control a) {s : ℝ≥0} (hs : (s:ℝ) ≤ c.δ) :
    1 ≤ Real.exp c.K * c.decay s := by
  have hk := (abs_nonneg _).trans (c.bounded 0)
  rw [decay,← Real.exp_add,Real.one_le_exp_iff]
  have h := (div_le_iff₀ c.duration).mpr (mul_le_mul_of_nonneg_left hs hk)
  rw [neg_mul,neg_div]
  exact sub_nonneg.mpr h

theorem rawNorm_bound (c : Control a) (d : ℝ) (hT : (T:ℝ) ≤ c.δ)
    (hu : Paths.PredictableField F.predictable u) (ω : Ω) :
    rawNorm d u T ω ≤ ENNReal.ofReal (Real.exp c.K) * Weighted.l2 T (c.weightedField d u ω) := by
  have hm : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => u p.1.1 p.1.2 p.2) :=
    Measurable.mono hu (MeasurableSpace.prod_mono (SheTheorem.predictable_le_ambient F) le_rfl) le_rfl
  have hs : Measurable (fun p : Plane => u p.1.toNNReal ω p.2) :=
    hm.comp (((measurable_real_toNNReal.comp measurable_fst).prodMk
      (measurable_const (a := ω))).prodMk measurable_snd)
  have hf : Measurable (fun p : Plane => Weighted.w d p * (u p.1.toNNReal ω p.2 : ℝ)) :=
    (Weighted.measurable_w d).mul (measurable_coe_nnreal_real.comp hs)
  have he : Clock.spaceTime T = Weighted.strip 0 T := by
    rw [Clock.spaceTime,Weighted.strip,Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  let K := ENNReal.ofReal (Real.exp c.K)
  have hb : K ≠ ∞ := ENNReal.ofReal_ne_top
  erw [rawNorm,he,eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hf.aestronglyMeasurable,ENNReal.toReal_ofNat,Weighted.l2]
  trans (∫⁻ p, K^(2:ℝ) * c.weightedField d u ω p ^ (2:ℝ) ∂Weighted.strip 0 T)^(1/2:ℝ)
  · apply ENNReal.rpow_le_rpow _ (by norm_num)
    apply lintegral_mono_ae
    filter_upwards [strip_points T] with p hp
    have ht : (p.1.toNNReal:ℝ) ≤ c.δ := by
      rw [Real.coe_toNNReal _ hp.1.le]
      exact hp.2.le.trans hT
    have hn : 0 ≤ Weighted.w d p * (u p.1.toNNReal ω p.2 : ℝ) :=
      mul_nonneg (heatKernel_nonneg _ _) (NNReal.coe_nonneg _)
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2),
      Real.eNorm_of_nonneg hn,weightedField]
    unfold K
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    apply ENNReal.rpow_le_rpow _ (by norm_num)
    apply ENNReal.ofReal_le_ofReal
    exact (le_mul_of_one_le_left hn (c.decay_lower ht)).trans_eq (by ring)
  · rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hb),
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),← ENNReal.rpow_mul,
      show (2:ℝ)*(1/2) = 1 by norm_num,ENNReal.rpow_one]

theorem JumpTilt.uniform_moment [F.IsRightContinuous]
    (j : JumpTilt c D μ X u l I Z Q) (hs : LocalSolution D c.γ μ X u)
    (hd : 4 ≤ d) (hT : (T:ℝ) < 1) (hδ : (T:ℝ) ≤ c.δ) {m₀ q : ℝ}
    (hm : (∫ z, heatKernel d z ∂μ.toMeasure) ≤ m₀) (hq : 1 ≤ q) (hq' : q < a.val) :
    (∫⁻ ω, rawNorm d u T ω ^ q ∂Q T) ≤
      ENNReal.ofReal (Real.exp c.K) ^ q * c.momentBound d m₀ q ∧
    ENNReal.ofReal (Real.exp c.K) ^ q * c.momentBound d m₀ q ≠ ∞ := by
  have hq₀ := zero_le_one.trans hq
  have hf := ENNReal.rpow_ne_top_of_nonneg (x := ENNReal.ofReal (Real.exp c.K)) hq₀ ENNReal.ofReal_ne_top
  refine ⟨?_,ENNReal.mul_ne_top hf (c.momentBound_ne d m₀ hq₀)⟩
  refine le_trans ?_ (mul_le_mul_right (j.strip_fatou hs hd hT hm hq hq') _)
  rw [← lintegral_const_mul' _ _ hf]
  apply lintegral_mono
  intro ω
  exact (ENNReal.rpow_le_rpow (c.rawNorm_bound d hδ hs.paths.predictable ω) hq₀).trans_eq
    (ENNReal.mul_rpow_of_nonneg _ _ hq₀)

end Unified.Local16.Control
