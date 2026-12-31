import Unified.Laplace30.RowsSchedule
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

/-- No relation between the two indices is presumed. One can fix
the mass sequence first and then choose the regularization sufficiently
far along any exhaustion. The same index version needs the thresholds. -/
theorem rows_exhaustion (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (grid : VanishingGrid.{u} α γ) :
    ∃ C : ℝ, 1 ≤ C ∧
    ∀ (ι : ℕ → Type*) [∀ n, Finite (ι n)] (T : ∀ n, ι n → ℝ≥0), (∀ n i, 0 < T n i) →
    ∀ (q b R : ∀ n, ι n → ℝ) (d : ℕ → ℝ), (∀ n, 0 < d n) →
    ∃ e : ℕ → ℝ, (∀ n, 0 ≤ e n) ∧ Tendsto e atTop (𝓝 0) ∧
      Tendsto (fun n => e n / d n) atTop (𝓝 0) ∧
      ∀ B : ℕ → Strong.Fixed α,
      Tendsto (fun m => (B m).ξ) atTop (𝓝 0) →
      (∀ R : ℝ, 0 < R → ∀ᶠ m in atTop, Icc (-R) R ⊆ (B m).A) →
      ∃ p : ℕ → ℕ, StrictMono p ∧ ∀ n m, p n ≤ m →
        rowsAt.{u} γ (T n) (q n) (b n) (R n) C (e n) (B m) := by
  obtain ⟨C,hC,h⟩ := rows_at_schedule.{u} ha hg grid
  refine ⟨C,hC,?_⟩
  intro ι ins T ht q b R d hd
  obtain ⟨e,ξ,M,he,he₀,he',hξ,hp⟩ := h ι T ht q b R d hd
  refine ⟨e,fun n => (he n).le,he₀,he',?_⟩
  intro B hx hr
  obtain ⟨p,hp',hx'⟩ := threshold_diagonal hx hr hξ
  exact ⟨p,hp',fun n m hm => hp n (B m) (hx' n m hm)⟩

/-- One schedule for every fixed finite grid i, simultaneously from n≥i. -/
theorem finite_grids (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (grid : VanishingGrid.{u} α γ) :
    ∃ C : ℝ, 1 ≤ C ∧
    ∀ (ι : ℕ → Type*) [∀ i, Finite (ι i)] (T : ∀ i, ι i → ℝ≥0), (∀ i j, 0 < T i j) →
    ∀ (q b R d : ℕ → ℝ), (∀ n, 0 < d n) →
    ∃ e ξ M : ℕ → ℝ, (∀ n, 0 ≤ e n) ∧ Tendsto e atTop (𝓝 0) ∧
      Tendsto (fun n => e n / d n) atTop (𝓝 0) ∧
      (∀ n, 0 < ξ n ∧ 0 < M n) ∧
      ∀ B : ℕ → Strong.Fixed α, (∀ᶠ n in atTop, atThreshold (B n) (ξ n) (M n)) →
      ∀ i, ∀ᶠ n in atTop, rowsAt.{u} γ (T i) (fun _ => q i) (fun _ => b i)
        (fun _ => R i) C (e n) (B n) := by
  obtain ⟨C,hC,h⟩ := rows_at_schedule.{u} ha hg grid
  refine ⟨C,hC,?_⟩
  intro ι ins T ht q b R d hd
  let J := fun n : ℕ => (Σ i : Fin (n+1), ι i.val)
  let τ := fun n (j : J n) => T j.1.val j.2
  let w := fun (a : ℕ → ℝ) n (j : J n) => a j.1.val
  obtain ⟨e,ξ,M,he,he₀,he',hξ,hp⟩ := h J τ (fun _ j => ht j.1.val j.2) (w q) (w b) (w R) d hd
  refine ⟨e,ξ,M,fun n => (he n).le,he₀,he',hξ,?_⟩
  intro B hB i
  filter_upwards [hB,eventually_ge_atTop i] with n hn hi
  intro Ω m P ip F iF jF D K hK j
  exact hp n (B n) hn Ω P F D K hK ⟨⟨i,Nat.lt_succ_of_le hi⟩,j⟩

end Unified.Laplace30.ShortTransfer
