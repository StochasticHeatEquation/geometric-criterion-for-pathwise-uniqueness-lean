import Unified.Laplace30.PairedTimes
import Unified.Laplace30.SelectMass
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

/-- For both actual observations one table of bounds, one error e n,
and one ordinary realized family per n. ξ and M are chosen before B.
All finite grids, times, centers and ramps use the same C. -/
theorem common_grid (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (grid : VanishingGrid.{u} α γ) :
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
        continuousOnBall (κ t) (q i) (b i) (R i) t (massPower α γ) C (e n)) := by
  obtain ⟨C,hC,h⟩ := finite_grids.{u} ha hg grid
  refine ⟨C,hC,?_⟩
  intro J Δ ℓ hΔ hℓ hJ q b R dn hd
  obtain ⟨e,ξ,M,he,he₀,he',hξ,hp⟩ := h (fun i => Fin (J i) ⊕ Fin (J i))
    (fun i => pairedTimes (J i) (Δ i) (ℓ i)) (fun i => paired_pos (hΔ i) (hℓ i) (hJ i))
    q b R dn hd
  refine ⟨e,ξ,M,he,he₀,he',hξ,?_⟩
  intro B hB i
  filter_upwards [hp B hB i] with n hn
  intro Ω m P ip F iF jF D κ hk
  exact both_times hn hk

end Unified.Laplace30.ShortTransfer
