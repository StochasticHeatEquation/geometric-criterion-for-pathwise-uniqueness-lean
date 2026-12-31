import Unified.Local16.TiltStripMoment
import Unified.Local16.Sublinear

/-! Absorption uses the finite stopped moment before any limit in n. -/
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

def momentRate (c : Control a) (d q : ℝ) :=
  (2:ℝ≥0∞)^q * ENNReal.ofReal (stableConst (15 * max 1 (C a)).toReal a.val q) *
    c.stripConst d q

def momentBound (c : Control a) (d m₀ q : ℝ) :=
  2 * ((2:ℝ≥0∞)^q * (ENNReal.ofReal (2 * Weighted.C * m₀))^q) +
    Single.allowance (2 * c.momentRate d q) c.γ

theorem momentRate_ne (c : Control a) (d : ℝ) {q : ℝ} (hq : 0 ≤ q) :
    c.momentRate d q ≠ ∞ :=
  ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq ENNReal.ofNat_ne_top)
    ENNReal.ofReal_ne_top) (c.stripConst_finite d hq)

theorem momentBound_ne (c : Control a) (d m₀ : ℝ) {q : ℝ} (hq : 0 ≤ q) :
    c.momentBound d m₀ q ≠ ∞ := by
  have hg := (one_div_pos.mpr (zero_lt_one.trans a.property.1)).le.trans c.admissible.1
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hq ENNReal.ofNat_ne_top)
    (ENNReal.rpow_ne_top_of_nonneg hq ENNReal.ofReal_ne_top)),
    Single.allowance_finite (ENNReal.mul_ne_top (by norm_num) (c.momentRate_ne d hq))
      hg c.admissible.2⟩

theorem stoppedNorm_meas [F.IsRightContinuous] (c : Control a) (d : ℝ)
    (hu : Paths.PredictableField F.predictable u) (n : ℕ) (T : ℝ≥0) :
    Measurable (c.stoppedNorm d u n T) := by
  have h := Tail.stopped_pathEnergy_meas (c.damped_pred d hu) (c.levelTime_stop d hu n T) T
    (c.levelTime_le d u n T)
  unfold stoppedNorm
  simp_rw [c.weighted_energy d hu]
  exact h.pow_const _

theorem stoppedNorm_finite (c : Control a) (d : ℝ)
    (hu : Paths.PredictableField F.predictable u) (n : ℕ) (T : ℝ≥0)
    {q : ℝ} (hq : 0 ≤ q) (ν : Measure Ω) [IsProbabilityMeasure ν] :
    (∫⁻ ω, c.stoppedNorm d u n T ω ^ q ∂ν) ≠ ∞ := by
  have hh : (∫⁻ ω, c.stoppedNorm d u n T ω ^ q ∂ν) ≤
      ∫⁻ _ : Ω, ((n:ℝ≥0∞)^(1/2:ℝ)) ^ q ∂ν :=
    lintegral_mono fun ω => ENNReal.rpow_le_rpow (c.level_L2 d hu n T ω) hq
  rw [lintegral_const,measure_univ,mul_one] at hh
  exact ne_top_of_le_ne_top (ENNReal.rpow_ne_top_of_nonneg hq
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (by simp))) hh

theorem JumpTilt.strip_absorb [F.IsRightContinuous]
    (j : JumpTilt c D μ X u l I Z Q) (hs : LocalSolution D c.γ μ X u)
    (hd : 4 ≤ d) (hT : (T:ℝ) < 1) (n : ℕ) {m₀ q : ℝ}
    (hm : (∫ z, heatKernel d z ∂μ.toMeasure) ≤ m₀) (hq : 1 ≤ q) (hq' : q < a.val) :
    (∫⁻ ω, c.stoppedNorm d u n T ω ^ q ∂Q T) ≤ c.momentBound d m₀ q := by
  have : IsProbabilityMeasure (Q T) := j.probability T
  have hq₀ := zero_le_one.trans hq
  have hg := (one_div_pos.mpr (zero_lt_one.trans a.property.1)).le.trans c.admissible.1
  refine Single.absorb (c.momentRate_ne d hq₀) hg c.admissible.2
    (c.stoppedNorm_finite d hs.paths.predictable n T hq₀ (Q T)) ?_
  apply (j.strip_moment hs hd hT n hm hq hq').trans_eq
  simp only [momentRate,mul_add,mul_assoc,ENNReal.rpow_mul]

theorem JumpTilt.strip_fatou [F.IsRightContinuous]
    (j : JumpTilt c D μ X u l I Z Q) (hs : LocalSolution D c.γ μ X u)
    (hd : 4 ≤ d) (hT : (T:ℝ) < 1) {m₀ q : ℝ}
    (hm : (∫ z, heatKernel d z ∂μ.toMeasure) ≤ m₀) (hq : 1 ≤ q) (hq' : q < a.val) :
    (∫⁻ ω, Weighted.l2 T (c.weightedField d u ω) ^ q ∂Q T) ≤ c.momentBound d m₀ q := by
  have hme (n : ℕ) := (c.stoppedNorm_meas d hs.paths.predictable n T).pow_const q
  have hb := fun n => j.strip_absorb hs hd hT n hm hq hq'
  refine (lintegral_mono_ae ?_).trans ((lintegral_liminf_le (u := atTop) hme).trans
    ((liminf_le_limsup).trans (limsup_le_of_le (h := Eventually.of_forall hb))))
  filter_upwards [(j.equivalent T _).mpr (c.level_exhaust hs hd hT)] with ω hω
  have he : Tendsto (fun n => c.stoppedNorm d u n T ω ^ q) atTop
      (𝓝 (Weighted.l2 T (c.weightedField d u ω) ^ q)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hω] with n hn
    rw [stoppedNorm,hn]
  exact he.liminf_eq.symm.le

end Unified.Local16.Control
