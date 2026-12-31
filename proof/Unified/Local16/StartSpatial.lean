import Unified.Local16.ShortSpatial
import Unified.Local16.ZeroStart

open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Stable.Laplace
open scoped NNReal InnerProductSpace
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

variable {η γ δ K N : ℝ} {n : ℕ}

open scoped ContDiff
universe v

/-- The cost and both cutoffs are fixed before choosing the solution,
the test family, or the potential. Use the same random-start specification at zero and at nonzero measures. -/
theorem start_spatial (a : Index) (hγ : 1/a.val ≤ γ ∧ γ < 1)
    (hd : d = 32 ∨ d = 128) (hS : IsCompact S)
    (K b L m₀ : ℝ) (hb : 0 ≤ b) (hL : 0 ≤ L) (n : ℕ) (hη : 0 < η) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Ioo 0 δ₀, δ < 1 ∧
    ∃ N l : ℝ, 0 < N ∧ AdmissibleCut a δ N γ K l ∧ 0 < lower a δ N γ K l S ∧
    ∀ {Ω : Type v} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
      {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
      {D : MarkedPRM a P F} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω}
      (A : ℝ → ℝ) (f : Fin n → ℝ → ℝ),
    ContDiff ℝ ∞ A → Function.support A ⊆ S → (∀ x, |A x| ≤ K) →
    (∀ x, |deriv A x| ≤ L) → (∀ x, |deriv (deriv A) x| ≤ L) →
    (∀ i, ContDiff ℝ ∞ (f i)) →
    (∀ i x, |f i x| + |deriv (f i) x| + |deriv (deriv (f i)) x| ≤ b * heatKernel (d/3) x) →
    pair μ (heatKernel d) ≤ m₀ →
    Shift.JumpStart D γ (fun _ => μ) X u →
    lower a δ N γ K l S ≤ P.real (success A μ X f d m₀ η δ.toNNReal) := by
  obtain ⟨δ₀,h₀,hs⟩ := short_spatial.{v} a hγ hd hS K b L m₀ hb hL n hη
  refine ⟨δ₀,h₀,?_⟩
  intro δ hδ
  obtain ⟨ht,N,l,hN,hl,hp,hb'⟩ := hs δ hδ
  refine ⟨ht,N,l,hN,hl,hp,?_⟩
  intro Ω m F P hP hF hF' D μ X u A f ha hsup hk h₁ h₂ hf henv hm sol
  refine hb' (D := D) (u := u) A f ha hsup hk h₁ h₂ hf henv hm ?_
  by_cases hz : μ = 0
  · subst μ
    exact Or.inr ⟨rfl,zero_of_jumpStart sol _⟩
  · exact Or.inl ((Shift.jump_start_iff.mpr ⟨hz,sol⟩).toSolution)

end Unified.Local16.Control
