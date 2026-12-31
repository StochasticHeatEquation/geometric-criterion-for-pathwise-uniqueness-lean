import Unified.Local16.ExpClock

open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace Unified.Local16.Control

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P] {c : Control a} {l : ℝ}
  {D : MarkedPRM a P F} {u : Paths.Field Ω} {X : Paths.Process Ω} {μ : FiniteMeasure ℝ}
  {I Z : ℝ≥0 → Ω → ℝ} {Q : ℝ≥0 → Measure Ω} {T : ℝ≥0}

open Unified.Gaussian Unified.Local16.WeakTime Unified.BridgeScale Unified.Tail
variable {φ ψ : Mild.Family} {B : ℝ} {f : Mild.Test}

open SheTheorem
variable {d b L : ℝ} {g : ℝ → ℝ}

def noiseExponent (c : Control a) := (1 - a.val*c.γ/2) / a.val
def clockCost (c : Control a) (d b L : ℝ) :=
  (ENNReal.ofReal (c.probeCost b L ^ a.val) *
    Weighted.holderC d a.val (a.val*c.γ)) ^ (1/a.val : ℝ)

theorem clockCost_ne (c : Control a) (d b L : ℝ) : c.clockCost d b L ≠ ∞ := by
  have ha := zero_lt_one.trans a.property.1
  have hj := (mul_lt_of_lt_one_right ha c.admissible.2).trans a.property.2
  exact ENNReal.rpow_ne_top_of_nonneg (one_div_pos.mpr ha).le
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Weighted.holderC_finite hj _ _))

theorem Probe.clock_root (h : Probe c d b L φ) (hd : 16 ≤ d) (hT : (T:ℝ) < 1)
    (hδ : (T:ℝ) ≤ c.δ) (hu : Paths.PredictableField F.predictable u) (ω : Ω) :
    let H := testInput c.γ u (Mild.onTime T φ)
    (noiseClock a H T ω)^(1/a.val:ℝ) ≤
      (c.clockCost d b L * ENNReal.ofReal T ^ c.noiseExponent) *
        (Weighted.l2 T (c.weightedField d u ω)) ^ c.γ := by
  intro H
  let j := a.val*c.γ
  have ha := zero_lt_one.trans a.property.1
  have hj := mul_pos ha ((one_div_pos.mpr ha).trans_le c.admissible.1)
  have hja := mul_lt_of_lt_one_right ha c.admissible.2
  have he := (one_div_pos.mpr ha).le
  have hm := c.weightedField_meas d hu ω
  have hh := Weighted.holder_short (by linarith : 4 ≤ d) T.val_nonneg hT
    a.property.2.le hj hja hm
  have hb : Measurable (fun p : ℝ × ℝ => c.weightedField d u ω p ^ j *
      ENNReal.ofReal (Weighted.w d p) ^ (a.val-j)) :=
    (hm.pow_const j).mul ((Weighted.measurable_w d).ennreal_ofReal.pow_const _)
  have hi : noiseClock a H T ω ≤ ENNReal.ofReal (c.probeCost b L ^ a.val) *
      ∫⁻ p, c.weightedField d u ω p ^ j * ENNReal.ofReal (Weighted.w d p) ^ (a.val-j)
        ∂Weighted.strip 0 T := by
    rw [noiseClock_eq,Tail.clock,NNReal.coe_zero,← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      Weighted.strip,lintegral_prod _ hb.aemeasurable,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono fun y => h.input_power hd hT hδ u ω hs y
  apply (ENNReal.rpow_le_rpow (hi.trans (mul_le_mul_right hh _)) he).trans_eq
  unfold clockCost noiseExponent
  simp only [ENNReal.mul_rpow_of_nonneg _ _ he,← ENNReal.rpow_mul,
    show a.val*c.γ*(1/a.val) = c.γ by field_simp,
    show (1-a.val*c.γ/2)*(1/a.val) = (1-a.val*c.γ/2)/a.val by ring]
  ac_rfl

theorem noiseExponent_pos (c : Control a) : 0 < c.noiseExponent := by
  have ha := zero_lt_one.trans a.property.1
  exact div_pos (sub_pos.mpr ((div_lt_one (by norm_num : (0:ℝ) < 2)).mpr
    ((mul_lt_of_lt_one_right ha c.admissible.2).trans a.property.2))) ha

def noisePrice (c : Control a) (d b L m₀ : ℝ) :=
  ENNReal.ofReal (stableConst (15 * max 1 (C a)).toReal a.val 1) *
    (c.clockCost d b L * (1 + c.momentBound d m₀ 1))

theorem noisePrice_ne (c : Control a) (d b L m₀ : ℝ) : c.noisePrice d b L m₀ ≠ ∞ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (c.clockCost_ne _ _ _)
    (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,c.momentBound_ne _ _ zero_le_one⟩))

theorem JumpTilt.probe_error [F.IsRightContinuous]
    (j : JumpTilt c D μ X u l I Z Q) (hs : LocalSolution D c.γ μ X u)
    (h : Probe c d b L φ) (hd : 16 ≤ d) (hT : (T:ℝ) < 1) (hδ : (T:ℝ) ≤ c.δ)
    {m₀ : ℝ} (hm : (∫ z, heatKernel d z ∂μ.toMeasure) ≤ m₀) {W : ℝ≥0 → Ω → ℝ}
    (hp : (∫⁻ ω, peak (size W) T ω ^ (1:ℝ) ∂Q T) ≤
      ENNReal.ofReal (stableConst (15 * max 1 (C a)).toReal a.val 1) *
        ∫⁻ ω, noiseClock a (testInput c.γ u (Mild.onTime T φ)) T ω ^ (1/a.val:ℝ) ∂Q T) :
    (∫⁻ ω, ‖W T ω‖ₑ ∂Q T) ≤ c.noisePrice d b L m₀ * ENNReal.ofReal T ^ c.noiseExponent := by
  have : IsProbabilityMeasure (Q T) := j.probability T
  simp only [ENNReal.rpow_one] at hp
  have hu := hs.paths.predictable
  have hg := (one_div_pos.mpr (zero_lt_one.trans a.property.1)).le.trans c.admissible.1
  have hv := j.strip_fatou hs (by linarith : 4 ≤ d) hT hm le_rfl a.property.1
  simp only [ENNReal.rpow_one] at hv
  let R := fun ω => Weighted.l2 T (c.weightedField d u ω)
  have hr : (∫⁻ ω, R ω ^ c.γ ∂Q T) ≤ 1 + c.momentBound d m₀ 1 := by
    trans ∫⁻ ω, 1 + R ω ∂Q T
    · apply lintegral_mono
      intro ω
      rcases le_total (R ω) 1 with hw|hw
      · exact (ENNReal.rpow_le_one hw hg).trans le_self_add
      · exact (ENNReal.rpow_le_rpow_of_exponent_le hw c.admissible.2.le).trans
          (by rw [ENNReal.rpow_one]; exact le_add_self)
    · rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]
      exact add_le_add le_rfl hv
  refine le_trans (lintegral_mono (fun ω => show ‖W T ω‖ₑ ≤ peak (size W) T ω from
    le_iSup_of_le T (le_iSup_of_le le_rfl le_rfl))) (hp.trans ?_)
  have ht := ENNReal.rpow_ne_top_of_nonneg c.noiseExponent_pos.le
    (ENNReal.ofReal_ne_top (r := (T:ℝ)))
  have hi := lintegral_mono (μ := Q T) (fun ω => h.clock_root hd hT hδ hu ω)
  rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (c.clockCost_ne _ _ _) ht)] at hi
  unfold noisePrice
  rw [mul_assoc]
  apply mul_le_mul_right
  apply (hi.trans (mul_le_mul_right hr _)).trans_eq
  ac_rfl

theorem Profile.clock_root (h : Profile c d b L g) (hd : 16 ≤ d) (hT : (T:ℝ) < 1)
    (hδ : (T:ℝ) ≤ c.δ) (hu : Paths.PredictableField F.predictable u) (ω : Ω) :
    let H := testInput c.γ u (Mild.onTime T (c.expTest g))
    (noiseClock a H T ω)^(1/a.val:ℝ) ≤
      (c.clockCost d b L * ENNReal.ofReal T ^ c.noiseExponent) *
        (Weighted.l2 T (c.weightedField d u ω)) ^ c.γ :=
  (h.probe hd).clock_root hd hT hδ hu ω

theorem JumpTilt.noise_error [F.IsRightContinuous]
    (j : JumpTilt c D μ X u l I Z Q) (hs : LocalSolution D c.γ μ X u)
    (h : Profile c d b L g) (hd : 16 ≤ d) (hT : (T:ℝ) < 1) (hδ : (T:ℝ) ≤ c.δ)
    {m₀ : ℝ} (hm : (∫ z, heatKernel d z ∂μ.toMeasure) ≤ m₀) {W : ℝ≥0 → Ω → ℝ}
    (hp : (∫⁻ ω, peak (size W) T ω ^ (1:ℝ) ∂Q T) ≤
      ENNReal.ofReal (stableConst (15 * max 1 (C a)).toReal a.val 1) *
        ∫⁻ ω, noiseClock a (testInput c.γ u (Mild.onTime T (c.expTest g))) T ω ^ (1/a.val:ℝ) ∂Q T) :
    (∫⁻ ω, ‖W T ω‖ₑ ∂Q T) ≤ c.noisePrice d b L m₀ * ENNReal.ofReal T ^ c.noiseExponent :=
  j.probe_error hs (h.probe hd) hd hT hδ hm hp

end Unified.Local16.Control
