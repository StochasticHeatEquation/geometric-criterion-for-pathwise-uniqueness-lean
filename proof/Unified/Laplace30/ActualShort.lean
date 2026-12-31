import Unified.Laplace30.MarkedReference
open MeasureTheory Filter Set SheTheorem
open Unified.Local16 Unified.Local17.Physical
open Unified.Local16.Window05 (massPower)
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Laplace30.ShortTransfer
universe u
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {α γ : ℝ} {T : ℝ≥0} {K : Terminal} {Y : DualOrder.GridFamily Ω}
    {U : State → Paths.Process Ω} {d : ClockRoot.Driver P F α} {B : Strong.Fixed α}


theorem r3_short_kernel (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (h : StableNear.{u} α γ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (T : ℝ≥0), 0 < T →
      ∀ (S : Set (ℝ → ℝ)) (L : ℝ), (∀ f ∈ S, Test f L) → UniformDecay S →
      ∀ ε : ℝ, 0 < ε → ∃ ξ₀ R : ℝ, 0 < ξ₀ ∧ 0 < R ∧
      ∀ r : Regularization α, r.ξ ≤ ξ₀ → Icc (-R) R ⊆ r.D →
      ∀ P : Terminal, SchemeTerminal.{u} r γ T P →
      ∀ f ∈ S, ∀ μ ν : State,
        0 ≤ delta P f μ ν ∧ delta P f μ ν ≤ value P f μ *
          (C * (T:ℝ)^(-(powerIndex α γ + 1/2)) * mass ν + ε) :=
  short_grid_kernel ha hg (near_grid ⟨ha.1,ha.2,hg.1,hg.2⟩ h)

theorem r3_short_cut (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (h : StableNear.{u} α γ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (T : ℝ≥0), 0 < T →
      ∀ (S : Set (ℝ → ℝ)) (L : ℝ), (∀ f ∈ S, Test f L) → UniformDecay S →
      ∀ ε : ℝ, 0 < ε → ∃ ξ₀ R : ℝ, 0 < ξ₀ ∧ 0 < R ∧
      ∀ r : Regularization α, r.ξ ≤ ξ₀ → Icc (-R) R ⊆ r.D →
      ∀ (Ω : Type u) [m : MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
        (F : Filtration ℝ≥0 m) [F.IsComplete Q] [F.IsRightContinuous]
        (D : ClockRoot.Driver Q F α),
      ∀ f ∈ S, ∀ μ ν : State, ∀ (X Y : Paths.Process Ω) (a b : Paths.Field Ω),
      SchemePath D r.scheme γ (μ+ν) X a → SchemePath D r.scheme γ μ Y b →
      let A := ∫ ω, payoff f (Y T ω) ∂Q
      let B := ∫ ω, payoff f (X T ω) ∂Q
      0 ≤ A-B ∧ A-B ≤ A * (C * (T:ℝ)^(-(powerIndex α γ + 1/2)) * mass ν + ε) :=
  short_grid_cut ha hg (near_grid ⟨ha.1,ha.2,hg.1,hg.2⟩ h)

theorem r3_common_grid (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (h : StableNear.{u} α γ) :
    ∃ C : ℝ, 1 ≤ C ∧
    ∀ (J : ℕ → ℕ) (Δ ℓ : ℕ → ℝ≥0), (∀ i, 0 < Δ i) → (∀ i, 0 < ℓ i) →
    (∀ i, (J i:ℝ≥0) * Δ i ≤ ℓ i) →
    ∀ (q b R dn : ℕ → ℝ), (∀ n, 0 < dn n) →
    ∃ e ξ M : ℕ → ℝ, (∀ n, 0 ≤ e n) ∧ Tendsto e atTop (𝓝 0) ∧
      Tendsto (fun n => e n / dn n) atTop (𝓝 0) ∧
      (∀ n, 0 < ξ n ∧ 0 < M n) ∧
      ∀ B : ℕ → Strong.Fixed α, (∀ᶠ n in atTop, atThreshold (B n) (ξ n) (M n)) →
      ∀ i, ∀ᶠ n in atTop,
      ∀ (Ω : Type u) [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (F : Filtration ℝ≥0 m) [F.IsComplete P] [F.IsRightContinuous]
        (D : ClockRoot.Driver P F α) (κ : ℝ≥0 → Terminal),
      (∀ μ : State, ∃ (X : Paths.Process Ω) (v : Paths.Field Ω),
        SchemePath D (B n).scheme γ μ X v ∧ ∀ t, P.map (X t) = κ t μ) →
      (∀ j : ℕ, 0 < j → j ≤ J i → continuousOnBall (κ ((j:ℝ≥0)*Δ i))
        (q i) (b i) (R i) ((j:ℝ)*(Δ i:ℝ)) (massPower α γ) C (e n)) ∧
      (∀ s u : ℝ≥0, ∀ j : Fin (J i),
        let t := (s+u+2*ℓ i) - (s+u+(j.val:ℝ≥0)*Δ i)
        continuousOnBall (κ t) (q i) (b i) (R i) t (massPower α γ) C (e n)) :=
  common_grid ha hg (near_grid ⟨ha.1,ha.2,hg.1,hg.2⟩ h)

theorem white_r3_short (hg : 1/(2:ℝ) ≤ γ ∧ γ < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (T : ℝ≥0), 0 < T →
      ∀ (S : Set (ℝ → ℝ)) (L : ℝ), (∀ f ∈ S, Test f L) → UniformDecay S →
      ∀ ε : ℝ, 0 < ε → ∃ ξ₀ R : ℝ, 0 < ξ₀ ∧ 0 < R ∧
      ∀ r : Regularization (2:ℝ), r.ξ ≤ ξ₀ → Icc (-R) R ⊆ r.D →
      ∀ P : Terminal, SchemeTerminal.{u} r γ T P →
      ∀ f ∈ S, ∀ μ ν : State,
        0 ≤ delta P f μ ν ∧ delta P f μ ν ≤ value P f μ *
          (C * (T:ℝ)^(-(powerIndex (2:ℝ) γ + 1/2)) * mass ν + ε) :=
  r3_short_kernel (by norm_num) hg (white_near γ)

end Unified.Laplace30.ShortTransfer
