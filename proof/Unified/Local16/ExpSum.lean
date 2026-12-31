import Unified.Local16.ExpCombine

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

def heatBudget (c : Control a) (d b L m₀ : ℝ) :=
  ENNReal.ofReal (c.heatPrice d b L) * (Weighted.sliceCost d * c.momentBound d m₀ 1)

theorem heatBudget_ne (c : Control a) (d b L m₀ : ℝ) : c.heatBudget d b L m₀ ≠ ∞ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top (Weighted.sliceCost_ne d) (c.momentBound_ne _ _ zero_le_one))

theorem JumpTilt.heat_weak_bound [F.IsRightContinuous]
    (j : JumpTilt c D μ X u l I Z Q) (sol : LocalSolution D c.γ μ X u)
    (h : Profile c d b L g) (hd : 16 ≤ d) (hT : (T:ℝ) < 1) (hδ : (T:ℝ) ≤ c.δ)
    (hm : (∫ z, heatKernel d z ∂μ.toMeasure) ≤ m₀) :
    (∫⁻ ω, c.heatLoss X g T ω ∂Q T) ≤
      c.heatBudget d b L m₀ * ENNReal.ofReal T ^ c.noiseExponent := by
  have hu := sol.paths.predictable
  have hv := j.strip_fatou sol (by linarith : 4 ≤ d) hT hm le_rfl a.property.1
  simp only [ENNReal.rpow_one] at hv
  let K := ENNReal.ofReal (c.heatPrice d b L) *
    (Weighted.sliceCost d * ENNReal.ofReal T ^ c.noiseExponent)
  have hk : K ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top (Weighted.sliceCost_ne d) (ENNReal.rpow_ne_top_of_nonneg
      c.noiseExponent_pos.le ENNReal.ofReal_ne_top))
  trans K * ∫⁻ ω, Weighted.l2 T (c.weightedField d u ω) ∂Q T
  · rw [← lintegral_const_mul' _ _ hk]
    apply lintegral_mono_ae
    filter_upwards [(j.equivalent T _).mpr (Mild.current_pair sol.paths T)] with ω hw
    refine (h.heat_bound hd hT hδ hu ω hw).trans ?_
    apply (mul_le_mul_right (c.flux_bound hd hT hu ω) _).trans_eq
    unfold K
    ac_rfl
  · apply (mul_le_mul_right hv K).trans_eq
    unfold heatBudget K
    ac_rfl

def price (c : Control a) (d b L R q m₀ : ℝ) (S : Set ℝ) :=
  c.heatBudget d b L m₀ + c.noisePrice d b L m₀ + c.highPrice d b R q S * c.momentBound d m₀ q

theorem price_ne (c : Control a) (d b L R m₀ : ℝ) (hS : IsCompact S) (hq : 1 ≤ q)
    (hq' : q < a.val) : c.price d b L R q m₀ S ≠ ∞ :=
  ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨c.heatBudget_ne _ _ _ _,c.noisePrice_ne _ _ _ _⟩,
    ENNReal.mul_ne_top (c.highPrice_ne _ _ _ (hq'.trans a.property.2) hS)
      (c.momentBound_ne _ _ (zero_le_one.trans hq))⟩

theorem JumpTilt.total [F.IsRightContinuous]
    (j : JumpTilt c D μ X u l I Z Q) (sol : LocalSolution D c.γ μ X u)
    (h : Profile c d b L g) (hd : 16 ≤ d) (hN : 0 < c.N)
    (hT : (T:ℝ) < 1) (hδ : (T:ℝ) = c.δ) (hq : 1 ≤ q) (hq' : q < a.val)
    (hs : Function.support c.A ⊆ S) (hS : IsCompact S)
    (hr : 0 ≤ R) (hw : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ S, 1 ≤ R * Weighted.w d (t,x))
    (hm : (∫ z, heatKernel d z ∂μ.toMeasure) ≤ m₀) :
    (∫⁻ ω, ‖c.terminalErr μ X g T ω‖ₑ ∂Q T) ≤
      c.price d b L R q m₀ S * ENNReal.ofReal
        (c.δ + c.δ ^ c.noiseExponent + c.highFactor q) := by
  have hh := j.heat_weak_bound sol h hd hT hδ.le hm
  have hi := j.height_error sol h hd hN hT hδ hq hq' hs hS hr hw hm
  apply (j.combine sol h hd hT hδ hm).trans
  apply (add_le_add (add_le_add hh hi) le_rfl).trans
  have ht := c.duration
  have he : 0 ≤ c.highFactor q := by unfold highFactor; positivity
  rw [hδ,ENNReal.ofReal_rpow_of_pos ht,ENNReal.ofReal_add (by positivity) he,
    ENNReal.ofReal_add ht.le (by positivity),add_right_comm,← add_mul,mul_add _ (_ + _)]
  exact add_le_add (mul_le_mul' le_self_add le_add_self) (mul_le_mul_left le_add_self _)

end Unified.Local16.Control
