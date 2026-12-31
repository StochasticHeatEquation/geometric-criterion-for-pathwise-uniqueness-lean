import Unified.Local16.ExpFinal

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

omit m in
theorem zero_exp_weak (c : Control a) (g : ℝ → ℝ) (T : ℝ≥0) (ω : Ω) :
    IntegrableOn (c.errorRate 0 0 g ω) (Ioc (0:ℝ) T) volume ∧
    c.terminalErr 0 0 g T ω = (∫ s in Ioc (0:ℝ) T, c.errorRate 0 0 g ω s) + 0 := by
  have hz : c.errorRate 0 0 g ω = 0 := by
    funext s
    simp [errorRate,pair,FiniteMeasure.toMeasure_zero]
  rw [hz]
  exact ⟨integrable_zero _ _ _, by simp [terminalErr,pair,FiniteMeasure.toMeasure_zero]⟩

universe v

theorem uniform_terminal (a : Index) (K γ b L m₀ : ℝ) (hd : d = 32 ∨ d = 128)
    (hq : 1 < q) (hq' : q < a.val) (hS : IsCompact S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : Control a), c.K = K → c.γ = γ →
    ∀ {Ω : Type v} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
      {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
      {D : MarkedPRM a P F} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω}
      {l : ℝ} {I Z : ℝ≥0 → Ω → ℝ} {Q : ℝ≥0 → Measure Ω} {g : ℝ → ℝ} {T : ℝ≥0},
    JumpTilt c D μ X u l I Z Q → LocalSolution D c.γ μ X u →
    Profile c d b L g → 0 < c.N → (T:ℝ) < 1 → (T:ℝ) = c.δ →
    Function.support c.A ⊆ S → (∫ z, heatKernel d z ∂μ.toMeasure) ≤ m₀ →
    Integrable (c.terminalErr μ X g T) (Q T) ∧
    (∫ ω, |pair (X T ω) g - pair μ (fun x => Real.exp (c.A x) * g x)| ∂Q T) ≤
      C * (c.δ + c.δ ^ ((1-a.val*γ/2)/a.val) + c.N^(1-q) * c.δ^(-q/2)) := by
  have hd' : 16 ≤ d := by rcases hd with rfl|rfl <;> norm_num
  obtain ⟨R,hr,hw⟩ := compact_weight hd' hS
  by_cases he : ∃ c : Control a, c.K = K ∧ c.γ = γ
  · obtain ⟨r,hk,hg⟩ := he
    refine ⟨(r.price d b L R q m₀ S).toReal, ENNReal.toReal_nonneg, ?_⟩
    intro c hk' hg' Ω m F P hP hF hF' D μ X u l I Z Q g T j sol h hn ht hδ hs hm
    rw [price_invariant (hk.trans hk'.symm) (hg.trans hg'.symm),← hg']
    exact j.terminal_estimate sol h hd' hn ht hδ hq hq' hs hS hr hw hm
  · exact ⟨0,le_rfl,fun c hk hg => False.elim (he ⟨c,hk,hg⟩)⟩

end Unified.Local16.Control
