import Unified.Laplace30.ShortCommon
import Unified.Laplace30.ThresholdLate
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

/-- Realized uses the original B106 path for each start, on a single noise.
All observation times refer to the very same law. -/
def rowsAt (γ : ℝ) {ι : Type*} (T : ι → ℝ≥0) (q b R : ι → ℝ) (C e : ℝ)
    (B : Strong.Fixed α) : Prop :=
  ∀ (Ω : Type u) [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 m) [F.IsComplete P] [F.IsRightContinuous]
    (D : ClockRoot.Driver P F α) (K : ℝ≥0 → Terminal),
    (∀ μ : State, ∃ (X : Paths.Process Ω) (a : Paths.Field Ω),
      SchemePath D B.scheme γ μ X a ∧ ∀ t, P.map (X t) = K t μ) →
    ∀ i, common (K (T i)) (q i) (b i) (R i) (T i) (massPower α γ) C e

theorem rows_at_schedule (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (grid : VanishingGrid.{u} α γ) :
    ∃ C : ℝ, 1 ≤ C ∧
    ∀ (ι : ℕ → Type*) [∀ n, Finite (ι n)] (T : ∀ n, ι n → ℝ≥0), (∀ n i, 0 < T n i) →
    ∀ (q b R : ∀ n, ι n → ℝ) (d : ℕ → ℝ), (∀ n, 0 < d n) →
    ∃ e ξ M : ℕ → ℝ, (∀ n, 0 < e n) ∧ Tendsto e atTop (𝓝 0) ∧
      Tendsto (fun n => e n / d n) atTop (𝓝 0) ∧
      (∀ n, 0 < ξ n ∧ 0 < M n) ∧
      ∀ n (B : Strong.Fixed α), atThreshold B (ξ n) (M n) →
        rowsAt.{u} γ (T n) (q n) (b n) (R n) C (e n) B := by
  obtain ⟨C,hC,h⟩ := short_finite_family.{u} ha hg grid
  refine ⟨C,hC,?_⟩
  intro ι ins T ht q b R d hd
  let A := fun n (i : ι n) => (((q n i ^ b n i)^2)⁻¹)
  let L := fun n (i : ι n) => 2+3/4*R n i*Real.sqrt (q n i)
  obtain ⟨e,he,he₀,he',hp⟩ := h ι T ht A L d hd
  choose ξ M hs using hp
  refine ⟨e,ξ,M,he,he₀,he',fun n => ⟨(hs n).1,(hs n).2.1⟩,?_⟩
  intro n B hB Ω m P ip F iF jF D K hK i
  exact common_of_box ((hs n).2.2 (ofFixed B) hB.1 hB.2 i _ (realized_fixed hK (T n i)))

end Unified.Laplace30.ShortTransfer
