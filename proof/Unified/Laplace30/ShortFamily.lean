import Unified.Laplace30.SmallErrors
open MeasureTheory Filter Set SheTheorem
open Unified.Local16 Unified.Local17.Physical
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Laplace30
universe u
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {α γ : ℝ} {T : ℝ≥0} {K : Terminal} {Y : DualOrder.GridFamily Ω}
    {U : State → Paths.Process Ω} {d : ClockRoot.Driver P F α} {B : Strong.Fixed α}

/-- One error sequence for an arbitrary finite triangular array of tests
and times. Once n is fixed all rows share both regularization thresholds.
The test is allowed to depend on the ordinary realized kernel. -/
theorem short_finite_family {α γ : ℝ} (ha : 1 < α ∧ α ≤ 2)
    (hg : 1/α ≤ γ ∧ γ < 1) (grid : VanishingGrid.{u} α γ) :
    ∃ C : ℝ, 1 ≤ C ∧
    ∀ (ι : ℕ → Type*) [∀ n, Finite (ι n)]
      (T : ∀ n, ι n → ℝ≥0), (∀ n i, 0 < T n i) →
    ∀ (L B : ∀ n, ι n → ℝ) (d : ℕ → ℝ), (∀ n, 0 < d n) →
    ∃ e : ℕ → ℝ, (∀ n, 0 < e n) ∧ Tendsto e atTop (𝓝 0) ∧
      Tendsto (fun n => e n / d n) atTop (𝓝 0) ∧
    ∀ n, ∃ ξ₀ R : ℝ, 0 < ξ₀ ∧ 0 < R ∧
    ∀ r : Regularization α, r.ξ ≤ ξ₀ → Icc (-R) R ⊆ r.D →
    ∀ i : ι n, ∀ P : Terminal, SchemeTerminal.{u} r γ (T n i) P →
    ∀ f : ℝ → ℝ, Test f (L n i) → (∀ x : ℝ, B n i < |x| → f x = 0) →
    ∀ μ ν : State, 0 ≤ delta P f μ ν ∧ delta P f μ ν ≤ value P f μ *
      (C * (T n i:ℝ)^(-(powerIndex α γ + 1/2)) * mass ν + e n) := by
  obtain ⟨C,hC,h⟩ := short_box_kernel ha hg grid
  refine ⟨C,hC,?_⟩
  intro ι ins T ht L B d hd
  obtain ⟨hp,hl,hq⟩ := smallError_limits hd
  refine ⟨smallError d,hp,hl,hq,?_⟩
  intro n
  exact simultaneous_box (α:=α) (ι:=ι n)
    (fun i r => ∀ P : Terminal, SchemeTerminal.{u} r γ (T n i) P →
      ∀ f : ℝ → ℝ, Test f (L n i) → (∀ x : ℝ, B n i < |x| → f x = 0) →
      ∀ μ ν : State, 0 ≤ delta P f μ ν ∧ delta P f μ ν ≤ value P f μ *
        (C * (T n i:ℝ)^(-(powerIndex α γ + 1/2)) * mass ν + smallError d n))
    (fun i => h _ (ht n i) (L n i) (B n i) _ (hp n))

end Unified.Laplace30
