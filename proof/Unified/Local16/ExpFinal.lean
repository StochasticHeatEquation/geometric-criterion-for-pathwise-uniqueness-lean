import Unified.Local16.ExpSum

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

theorem Profile.terminal_meas (h : Profile c d b L g) (hd : 0 < d)
    (μ : FiniteMeasure ℝ) (ha : Adapted F X) (T : ℝ≥0) :
    Measurable (c.terminalErr μ X g T) := by
  have hb (x) : ‖g x‖ ≤ b * heatKernel (d/3) 0 := by
    rw [Real.norm_eq_abs]
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans
      ((le_add_of_nonneg_right (abs_nonneg _)).trans
        ((h.envelope x).trans (mul_le_mul_of_nonneg_left
          (heatKernel_le_at_zero (by positivity) x) h.bnn)))
  have hm : Measurable (fun ν : FiniteMeasure ℝ => (ν : Measure ℝ)) := measurable_subtypeVal
  have hg := h.smooth.continuous.measurable
  have hi (ν : FiniteMeasure ℝ) : Integrable g (ν : Measure ℝ) :=
    (integrable_const _).mono' hg.aestronglyMeasurable (ae_of_all _ hb)
  have hp : Measurable (fun ν : FiniteMeasure ℝ => pair ν g) := by
    simp only [pair,integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hi _)]
    exact ((Measure.measurable_lintegral hg.ennreal_ofReal).comp hm).ennreal_toReal.sub
      ((Measure.measurable_lintegral hg.neg.ennreal_ofReal).comp hm).ennreal_toReal
  exact (hp.comp ((ha T).mono (F.le T) le_rfl)).sub measurable_const

theorem price_invariant {c' : Control a} (hk : c.K = c'.K) (hg : c.γ = c'.γ)
    (d b L R q m₀ : ℝ) (S : Set ℝ) :
    c.price d b L R q m₀ S = c'.price d b L R q m₀ S := by
  unfold price heatBudget heatPrice noisePrice clockCost probeCost highPrice heightCost
    momentBound momentRate stripConst
  rw [hk,hg]

theorem JumpTilt.terminal_estimate [F.IsRightContinuous]
    (j : JumpTilt c D μ X u l I Z Q) (sol : LocalSolution D c.γ μ X u)
    (h : Profile c d b L g) (hd : 16 ≤ d) (hN : 0 < c.N)
    (hT : (T:ℝ) < 1) (hδ : (T:ℝ) = c.δ) (hq : 1 < q) (hq' : q < a.val)
    (hs : Function.support c.A ⊆ S) (hS : IsCompact S)
    (hr : 0 ≤ R) (hw : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ S, 1 ≤ R * Weighted.w d (t,x))
    (hm : (∫ z, heatKernel d z ∂μ.toMeasure) ≤ m₀) :
    Integrable (c.terminalErr μ X g T) (Q T) ∧
    (∫ ω, |pair (X T ω) g - pair μ (fun x => Real.exp (c.A x) * g x)| ∂Q T) ≤
      (c.price d b L R q m₀ S).toReal *
        (c.δ + c.δ ^ ((1-a.val*c.γ/2)/a.val) + c.N^(1-q) * c.δ^(-q/2)) := by
  have hi := j.total sol h hd hN hT hδ hq.le hq' hs hS hr hw hm
  have hf := ENNReal.mul_ne_top (c.price_ne d b L R m₀ hS hq.le hq') (ENNReal.ofReal_ne_top
    (r := c.δ + c.δ ^ c.noiseExponent + c.highFactor q))
  have he := (h.terminal_meas (by linarith) μ sol.paths.adapted T).aestronglyMeasurable (μ := Q T)
  refine ⟨⟨he,lt_of_le_of_lt hi (lt_top_iff_ne_top.mpr hf)⟩,?_⟩
  have ht := c.duration
  have ha := ENNReal.toReal_mono hf hi
  rw [← integral_norm_eq_lintegral_eNorm he,ENNReal.toReal_mul,ENNReal.toReal_ofReal
    (by unfold highFactor; positivity)] at ha
  exact ha

theorem zero_terminal (c : Control a) (g : ℝ → ℝ) (T : ℝ≥0) (ν : Measure Ω) :
    Integrable (c.terminalErr 0 0 g T) ν ∧
    (∫ ω, |c.terminalErr 0 0 g T ω| ∂ν) = 0 := by
  have hz : c.terminalErr (Ω := Ω) 0 0 g T = 0 := by
    funext ω
    simp [terminalErr,pair,FiniteMeasure.toMeasure_zero]
  rw [hz]
  simp

end Unified.Local16.Control
