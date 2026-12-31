import Unified.Laplace30.CommonReceiver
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

/-- A right inverse from below, for eventually selecting an attainable
finite set of rows on each regularization index. -/
theorem attainable {p : ℕ → ℕ} (hp : StrictMono p) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧ ∀ᶠ n in atTop, p (k n) ≤ n := by
  let k := fun n => Nat.findGreatest (fun i => p i ≤ n) n
  refine ⟨k,tendsto_atTop.2 ?_,?_⟩
  · intro j
    filter_upwards [eventually_ge_atTop (p j)] with n hn
    exact Nat.le_findGreatest ((hp.id_le j).trans hn) hn
  · filter_upwards [eventually_ge_atTop (p 0)] with n hn
    exact Nat.findGreatest_spec (P:=fun i => p i ≤ n) (Nat.zero_le n) hn

/-- Keep the entire sequence of regularizations fixed. The denominator
is chosen along the prescribed scale d at a possibly slower rate. -/
theorem select_masses (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (grid : VanishingGrid.{u} α γ) :
    ∃ C : ℝ, 1 ≤ C ∧
    ∀ (ι : ℕ → Type*) [∀ i, Finite (ι i)] (T : ∀ i, ι i → ℝ≥0), (∀ i j, 0 < T i j) →
    ∀ (q b R d : ℕ → ℝ), (∀ n, 0 < d n) → Tendsto d atTop (𝓝 0) →
    ∀ B : ℕ → Strong.Fixed α,
      Tendsto (fun n => (B n).ξ) atTop (𝓝 0) →
      (∀ r : ℝ, 0 < r → ∀ᶠ n in atTop, Icc (-r) r ⊆ (B n).A) →
    ∃ (e : ℕ → ℝ) (k : ℕ → ℕ), (∀ n, 0 ≤ e n) ∧ Tendsto e atTop (𝓝 0) ∧
      Tendsto k atTop atTop ∧ Tendsto (d ∘ k) atTop (𝓝 0) ∧
      Tendsto (fun n => e n / d (k n)) atTop (𝓝 0) ∧
      ∀ i, ∀ᶠ n in atTop, rowsAt.{u} γ (T i) (fun _ => q i) (fun _ => b i)
        (fun _ => R i) C (e n) (B n) := by
  obtain ⟨C,hC,h⟩ := rows_at_schedule.{u} ha hg grid
  refine ⟨C,hC,?_⟩
  intro ι ins T ht q b R d hd hd₀ B hx hr
  let J := fun n : ℕ => (Σ i : Fin (n+1), ι i.val)
  let τ := fun n (j : J n) => T j.1.val j.2
  let w := fun (a : ℕ → ℝ) n (j : J n) => a j.1.val
  obtain ⟨e,ξ,M,he,he₀,he',hξ,hp⟩ := h J τ (fun _ j => ht j.1.val j.2) (w q) (w b) (w R) d hd
  obtain ⟨p,hm,hx'⟩ := threshold_diagonal hx hr hξ
  obtain ⟨k,hk,hs⟩ := attainable hm
  refine ⟨e ∘ k,k,fun n => (he _).le,he₀.comp hk,hk,hd₀.comp hk,he'.comp hk,?_⟩
  intro i
  filter_upwards [hs,hk.eventually (eventually_ge_atTop i)] with n hn hi
  intro Ω m P ip F iF jF D K hK j
  exact hp (k n) (B n) (hx' _ _ hn) Ω P F D K hK ⟨⟨i,Nat.lt_succ_of_le hi⟩,j⟩

end Unified.Laplace30.ShortTransfer
