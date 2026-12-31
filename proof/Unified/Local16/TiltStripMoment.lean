import Unified.Local16.TiltStrip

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

def stoppedNorm (c : Control a) (d : ℝ) (u : Paths.Field Ω) (n : ℕ) (T : ℝ≥0) (ω : Ω) :=
  Weighted.l2 (c.levelTime d u n T ω) (c.weightedField d u ω)

def stripConst (c : Control a) (d q : ℝ) :=
  (ENNReal.ofReal (Weighted.C^a.val) * Weighted.holderC d a.val (a.val*c.γ))^(q/a.val)

theorem stripConst_finite (c : Control a) (d : ℝ) {q : ℝ} (hq : 0 ≤ q) :
    c.stripConst d q ≠ ∞ := by
  have ha := zero_lt_one.trans a.property.1
  have hj := (mul_lt_of_lt_one_right ha c.admissible.2).trans a.property.2
  exact ENNReal.rpow_ne_top_of_nonneg (div_nonneg hq ha.le)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Weighted.holderC_finite hj _ _))

theorem clock_power (c : Control a) (hd : 4 ≤ d) (hT : (T:ℝ) < 1)
    (hu : Paths.PredictableField F.predictable u) (n : ℕ) (ω : Ω) {q : ℝ} (hq : 0 ≤ q) :
    (Tail.clock a.val 0 (c.levelTime d u n T ω) (c.weightedInput hd hT u) ω)^(q/a.val) ≤
      c.stripConst d q * (c.stoppedNorm d u n T ω)^(q*c.γ) := by
  have ha := zero_lt_one.trans a.property.1
  have he := div_nonneg hq ha.le
  apply (ENNReal.rpow_le_rpow
    (c.weighted_clock hd hT (c.levelTime_le d u n T ω) hu ω) he).trans_eq
  rw [mul_comm (_ ^ (a.val*c.γ)),← mul_assoc,ENNReal.mul_rpow_of_nonneg _ _ he,
    ← ENNReal.rpow_mul,show a.val*c.γ*(q/a.val) = q*c.γ by field_simp]
  rfl

theorem JumpTilt.strip_moment [F.IsRightContinuous]
    (j : JumpTilt c D μ X u l I Z Q) (hs : LocalSolution D c.γ μ X u)
    (hd : 4 ≤ d) (hT : (T:ℝ) < 1) (n : ℕ) {m₀ q : ℝ}
    (hm : (∫ z, heatKernel d z ∂μ.toMeasure) ≤ m₀) (hq : 1 ≤ q) (hq' : q < a.val) :
    let R := c.stoppedNorm d u n T
    let B := 15 * max 1 (C a)
    (∫⁻ ω, (R ω)^q ∂Q T) ≤ (2:ℝ≥0∞)^q * ((ENNReal.ofReal (2 * Weighted.C * m₀))^q +
      ENNReal.ofReal (stableConst B.toReal a.val q) *
        (c.stripConst d q * ∫⁻ ω, (R ω)^(q*c.γ) ∂Q T)) := by
  intro R B
  have : IsProbabilityMeasure (Q T) := j.probability T
  have hq₀ := zero_le_one.trans hq
  obtain ⟨M,N,_,_,_,_,_,_,he,hp⟩ := j.weighted_stop hs hd hT n
  let K := ENNReal.ofReal (2 * Weighted.C * m₀)
  trans ∫⁻ ω, (2:ℝ≥0∞)^q * (K^q + (peak (size N) T ω)^q) ∂Q T
  · apply lintegral_mono_ae
    filter_upwards [he] with ω hw
    have hN : ‖N T ω‖ₑ ≤ peak (size N) T ω := le_iSup_of_le T (le_iSup_of_le le_rfl le_rfl)
    have hi : R ω ≤ K + peak (size N) T ω :=
      (hw.1.strip_norm hd (c.levelTime_le d u n T ω) hm (hw.2 T le_rfl)).trans (by gcongr)
    exact (ENNReal.rpow_le_rpow hi hq₀).trans
      (ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow _ _ hq₀)
  · rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq₀ ENNReal.ofNat_ne_top),
      lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]
    refine mul_le_mul_right (add_le_add le_rfl ((hp q hq hq').trans ?_)) _
    apply mul_le_mul_right
    rw [← lintegral_const_mul' _ _ (c.stripConst_finite d hq₀)]
    exact lintegral_mono fun ω => c.clock_power hd hT hs.paths.predictable n ω hq₀

end Unified.Local16.Control
