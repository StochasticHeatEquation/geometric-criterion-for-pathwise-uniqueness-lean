import Unified.Local16.ExpHeight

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

def heightLoss (c : Control a) (u : Paths.Field Ω) (g : ℝ → ℝ) (T : ℝ≥0) (ω : Ω) :=
  ∫⁻ s in Ioc (0:ℝ) T, ‖∫ y, c.missed u g ω s y * (u s.toNNReal ω y : ℝ)‖ₑ

def highFactor (c : Control a) (q : ℝ) := c.N^(1-q) * c.δ^(-q/2)

def highPrice (c : Control a) (d b R q : ℝ) (S : Set ℝ) :=
  ENNReal.ofReal (c.heightCost d b R q) * (volume S)^(1-q/2)

theorem highPrice_ne (c : Control a) (d b R : ℝ) (hq : q < 2) (hS : IsCompact S) :
    c.highPrice d b R q S ≠ ∞ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) hS.measure_lt_top.ne)

theorem Profile.height_bound (h : Profile c d b L g) (hd : 16 ≤ d) (hN : 0 < c.N)
    (hT : (T:ℝ) < 1) (hδ : (T:ℝ) = c.δ) (hq : 1 ≤ q) (hq₂ : q < 2)
    (hs : Function.support c.A ⊆ S) (hS : IsCompact S)
    (hr : 0 ≤ R) (hw : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ S, 1 ≤ R * Weighted.w d (t,x))
    (hu : Paths.PredictableField F.predictable u) (ω : Ω) :
    c.heightLoss u g T ω ≤ c.highPrice d b R q S * ENNReal.ofReal (c.highFactor q) *
      Weighted.l2 T (c.weightedField d u ω)^q := by
  let B := c.heightCost d b R q * (c.N^(1-q) / c.δ)
  let U := c.weightedField d u ω
  have hm := c.weightedField_meas d hu ω
  have hv : Measurable (fun p : ℝ × ℝ => U p ^ q * S.indicator (fun _ => (1:ℝ≥0∞)) p.2) :=
    (hm.pow_const q).mul ((measurable_const.indicator hS.measurableSet).comp measurable_snd)
  have hh := support_holder hS (zero_lt_one.trans_le hq) hq₂ hm T
  trans ENNReal.ofReal B * ∫⁻ p, U p ^ q * S.indicator (fun _ => (1:ℝ≥0∞)) p.2 ∂Weighted.strip 0 T
  · rw [heightLoss,← Measure.restrict_congr_set Ioo_ae_eq_Ioc,Weighted.strip,
      lintegral_prod _ hv.aemeasurable,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s ht
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact (eNorm_integral_le_lintegral_eNorm _).trans
      (lintegral_mono (h.missed_bound hd hN hT hδ hq hs hr hw u ω ht))
  · apply (mul_le_mul_right hh (ENNReal.ofReal B)).trans_eq
    have h₀ := c.heightCost_nn d q h.bnn hr
    have ht := c.duration
    have he : ENNReal.ofReal (c.N^(1-q) / c.δ) * ENNReal.ofReal c.δ ^ (1-q/2) =
        ENNReal.ofReal (c.highFactor q) := by
      rw [ENNReal.ofReal_rpow_of_pos ht,← ENNReal.ofReal_mul (by positivity),highFactor,
        div_eq_mul_inv,mul_assoc,← Real.rpow_neg_one,← Real.rpow_add ht,
        show (-1:ℝ)+(1-q/2) = -q/2 by ring]
    unfold highPrice B
    rw [hδ,ENNReal.ofReal_mul h₀,ENNReal.mul_rpow_of_nonneg _ _ (by linarith : 0 ≤ 1-q/2),← he]
    ac_rfl

theorem JumpTilt.height_error [F.IsRightContinuous]
    (j : JumpTilt c D μ X u l I Z Q) (sol : LocalSolution D c.γ μ X u)
    (h : Profile c d b L g) (hd : 16 ≤ d) (hN : 0 < c.N)
    (hT : (T:ℝ) < 1) (hδ : (T:ℝ) = c.δ) (hq : 1 ≤ q) (hq' : q < a.val)
    (hs : Function.support c.A ⊆ S) (hS : IsCompact S)
    (hr : 0 ≤ R) (hw : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ S, 1 ≤ R * Weighted.w d (t,x))
    (hm : (∫ z, heatKernel d z ∂μ.toMeasure) ≤ m₀) :
    (∫⁻ ω, c.heightLoss u g T ω ∂Q T) ≤
      c.highPrice d b R q S * c.momentBound d m₀ q * ENNReal.ofReal (c.highFactor q) := by
  have hq₂ := hq'.trans a.property.2
  refine (lintegral_mono (h.height_bound hd hN hT hδ hq hq₂ hs hS hr hw sol.paths.predictable)).trans ?_
  rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (c.highPrice_ne _ _ _ hq₂ hS)
    ENNReal.ofReal_ne_top),mul_right_comm]
  exact mul_le_mul_left (mul_le_mul_right (j.strip_fatou sol (by linarith : 4 ≤ d) hT hm hq hq') _) _

end Unified.Local16.Control
