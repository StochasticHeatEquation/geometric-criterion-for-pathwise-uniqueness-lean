import Unified.Local16.HeatWindowPath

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

variable {m₀ : ℝ}



def linearPrice (c : Control a) (d b L m₀ : ℝ) :=
  ENNReal.ofReal (jetCost c.K L b) *
    (ENNReal.ofReal (Real.exp c.K * (2*m₀)) + c.noisePrice d 1 0 m₀)

theorem linearPrice_ne (c : Control a) (d b L m₀ : ℝ) : c.linearPrice d b L m₀ ≠ ∞ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,c.noisePrice_ne _ _ _ _⟩)

theorem linearPrice_invariant {c' : Control a} (hk : c.K = c'.K) (hg : c.γ = c'.γ)
    (d b L m₀ : ℝ) :
    c.linearPrice d b L m₀ = c'.linearPrice d b L m₀ := by
  unfold linearPrice noisePrice clockCost probeCost momentBound momentRate stripConst
  rw [hk,hg]

theorem JumpTilt.heat_linear [F.IsRightContinuous]
    (j : JumpTilt c D μ X u l I Z Q) (sol : LocalSolution D c.γ μ X u)
    (h : Profile c d b L g) (hd : 16 ≤ d) (hT : (T:ℝ) < 1) (hδ : (T:ℝ) = c.δ)
    (hm : (∫ z, heatKernel d z ∂μ.toMeasure) ≤ m₀) :
    (∫⁻ ω, c.heatLoss X g T ω ∂Q T) ≤ c.linearPrice d b L m₀ * ENNReal.ofReal c.δ := by
  have : IsProbabilityMeasure (Q T) := j.probability T
  obtain ⟨B,hB⟩ := c.backward_regular hd hT hδ.le
  obtain ⟨W,_,_,_,he,hq⟩ := j.time_weak sol hB
  have hn := j.probe_error sol (c.backward_probe d) hd hT hδ.le hm (hq 1 le_rfl a.property.1)
  have hw := hn.trans (mul_le_of_le_one_right' (ENNReal.rpow_le_one
    (ENNReal.ofReal_le_one.mpr hT.le) c.noiseExponent_pos.le))
  have hj := jetCost_nn c.K h.Lnn h.bnn
  trans ∫⁻ ω, ENNReal.ofReal (jetCost c.K L b * c.δ) *
      (ENNReal.ofReal (Real.exp c.K * (2*m₀)) + ‖W T ω‖ₑ) ∂Q T
  · apply lintegral_mono_ae
    filter_upwards [he,(j.equivalent T _).mpr (Mild.current_pair sol.paths T)] with ω ha hp
    exact h.window_path hd hT hδ sol.paths.predictable hm ω hp ha.1 ha.2
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_left measurable_const,
      lintegral_const,measure_univ,mul_one,ENNReal.ofReal_mul hj]
    apply (mul_le_mul_right (add_le_add le_rfl hw) _).trans_eq
    unfold linearPrice
    ac_rfl

end Unified.Local16.Control
