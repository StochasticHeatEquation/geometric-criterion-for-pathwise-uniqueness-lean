import Unified.Local16.ShortTransfer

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
the test family, or the potential. The second branch includes the absorbed zero path. -/
theorem short_spatial (a : Index) (hγ : 1/a.val ≤ γ ∧ γ < 1)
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
    (Unified.Stable.Solution D γ μ X u ∨ (μ = 0 ∧ ∀ᵐ w ∂P, X δ.toNNReal w = 0)) →
    lower a δ N γ K l S ≤ P.real (success A μ X f d m₀ η δ.toNNReal) := by
  let p := (1+a.val)/2
  have hp : 1 < p := by unfold p; linarith [a.property.1]
  have hp' : p < a.val := by unfold p; linarith [a.property.1]
  obtain ⟨C,_,hc⟩ := uniform_terminal.{v} a K γ b L m₀ hd hp hp' hS
  obtain ⟨δ₀,h₀,hs⟩ := choose_sizes a hγ K C n hη hp
  refine ⟨δ₀,h₀,?_⟩
  intro δ hδ
  obtain ⟨ht,N,l,hN,hl,hbudget⟩ := hs δ hδ
  refine ⟨ht,N,l,hN,hl,lower_pos ..,?_⟩
  intro Ω m F P hP hF hF' D μ X u A f ha hsup hk h₁ h₂ hf henv hm hsol
  have hd' : 16 ≤ d := by rcases hd with rfl|rfl <;> norm_num
  have hT : (δ.toNNReal:ℝ) = δ := Real.coe_toNNReal _ hδ.1.le
  let c : Control a := ⟨δ,N,γ,K,A,S,hδ.1,hN.le,hγ,ha.continuous.measurable,
    hsup,hS.measurableSet,hS.measure_lt_top.ne,hk⟩
  have hprof (i) : Profile c d b L (f i) := ⟨ha,hf i,hb,hL,h₁,h₂,henv i⟩
  rcases hsol with sol|⟨rfl,hz⟩
  · have hx : LocalSolution D c.γ μ X u := sol.toLocal
    have htime := hT.trans_lt ht
    refine short_transfer (c := c) hx hd' htime hT hm hprof hη hl hbudget ?_
    intro I Z Q j i
    exact hc c rfl rfl j hx (hprof i) hN htime hT hsup hm
  · have hm' : 0 ≤ m₀ := by simpa [pair,FiniteMeasure.toMeasure_zero] using hm
    rw [zero_success P A f hη hm' hz]
    exact lower_le_one a hδ.1 hl.1 N γ K S

end Unified.Local16.Control
