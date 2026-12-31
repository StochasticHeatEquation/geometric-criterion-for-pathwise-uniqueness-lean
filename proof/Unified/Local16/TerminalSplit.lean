import Unified.Local16.HeatLinear
import Unified.Local16.ExpUniform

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

theorem JumpTilt.terminal_split [F.IsRightContinuous]
    (j : JumpTilt c D μ X u l I Z Q) (sol : LocalSolution D c.γ μ X u)
    (h : Profile c d b L g) (hd : 16 ≤ d) (hN : 0 < c.N)
    (hT : (T:ℝ) < 1) (hδ : (T:ℝ) = c.δ) (hq : 1 ≤ q) (hq' : q < a.val)
    (hs : Function.support c.A ⊆ S) (hS : IsCompact S)
    (hr : 0 ≤ R) (hw : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ S, 1 ≤ R * Weighted.w d (t,x))
    (hm : (∫ z, heatKernel d z ∂μ.toMeasure) ≤ m₀) :
    (∫⁻ ω, ‖c.terminalErr μ X g T ω‖ₑ ∂Q T) ≤
      c.linearPrice d b L m₀ * ENNReal.ofReal c.δ +
      c.noisePrice d b L m₀ * ENNReal.ofReal c.δ ^ c.noiseExponent +
      c.highPrice d b R q S * c.momentBound d m₀ q * ENNReal.ofReal (c.highFactor q) := by
  refine (j.combine sol h hd hT hδ hm).trans ?_
  rw [hδ,add_right_comm]
  exact add_le_add (add_le_add (j.heat_linear sol h hd hT hδ hm) le_rfl)
    (j.height_error sol h hd hN hT hδ hq hq' hs hS hr hw hm)

theorem JumpTilt.finite_tests [F.IsRightContinuous]
    (j : JumpTilt c D μ X u l I Z Q) (sol : LocalSolution D c.γ μ X u)
    {n : ℕ} (f : Fin n → ℝ → ℝ) (h : ∀ i, Profile c d b L (f i)) (hd : 16 ≤ d) (hN : 0 < c.N)
    (hT : (T:ℝ) < 1) (hδ : (T:ℝ) = c.δ) (hq : 1 < q) (hq' : q < a.val)
    (hs : Function.support c.A ⊆ S) (hS : IsCompact S)
    (hr : 0 ≤ R) (hw : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ S, 1 ≤ R * Weighted.w d (t,x))
    (hm : (∫ z, heatKernel d z ∂μ.toMeasure) ≤ m₀) :
    (∫ ω, ∑ i, |c.terminalErr μ X (f i) T ω| ∂Q T) ≤
      (n : ℝ) * ((c.price d b L R q m₀ S).toReal *
        (c.δ + c.δ ^ ((1-a.val*c.γ/2)/a.val) + c.N^(1-q) * c.δ^(-q/2))) := by
  have he (i) := j.terminal_estimate sol (h i) hd hN hT hδ hq hq' hs hS hr hw hm
  rw [integral_finsetSum _ (fun i _ => (he i).1.abs)]
  apply le_trans (Finset.sum_le_sum fun i _ => (he i).2)
  simp

end Unified.Local16.Control
