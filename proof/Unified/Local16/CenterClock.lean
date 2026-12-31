import Unified.Local16.CenterNoise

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

variable {S : Set ℝ} {R q m₀ : ℝ}

variable {H : Ω → ℝ≥0 → ℝ → ℝ} {W : ℝ≥0 → Ω → ℝ}

theorem JumpTilt.probe_clock_finite [F.IsRightContinuous]
    (j : JumpTilt c D μ X u l I Z Q) (hs : LocalSolution D c.γ μ X u)
    (h : Probe c d b L φ) (hd : 16 ≤ d) (hT : (T:ℝ) < 1) (hδ : (T:ℝ) ≤ c.δ)
    {m₀ : ℝ} (hm : (∫ z, heatKernel d z ∂μ.toMeasure) ≤ m₀) :
    (∫⁻ ω, noiseClock a (testInput c.γ u (Mild.onTime T φ)) T ω ^ (1/a.val:ℝ) ∂Q T) < ∞ := by
  have : IsProbabilityMeasure (Q T) := j.probability T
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
  have ht := ENNReal.rpow_ne_top_of_nonneg c.noiseExponent_pos.le
    (ENNReal.ofReal_ne_top (r := (T:ℝ)))
  have hi := lintegral_mono (μ := Q T) (fun ω => h.clock_root hd hT hδ hu ω)
  rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (c.clockCost_ne _ _ _) ht)] at hi
  apply (hi.trans (mul_le_mul_right hr _)).trans_lt
  exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top (ENNReal.mul_ne_top (c.clockCost_ne _ _ _) ht)
    (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,c.momentBound_ne _ _ zero_le_one⟩))

end Unified.Local16.Control
