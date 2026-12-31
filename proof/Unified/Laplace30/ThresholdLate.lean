import Unified.Laplace30.ShortFamily
open MeasureTheory Filter Set SheTheorem
open Unified.Local16 Unified.Local17.Physical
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

/-- The threshold schedule is chosen after the target error scale. -/
def atThreshold (B : Strong.Fixed α) (ξ R : ℝ) := B.ξ ≤ ξ ∧ Icc (-R) R ⊆ B.A

theorem choose_late {P : ℕ → ℕ → Prop} (h : ∀ n, ∀ᶠ m in atTop, P n m) :
    ∃ p : ℕ → ℕ, StrictMono p ∧ ∀ n m, p n ≤ m → P n m := by
  choose N hN using fun n => eventually_atTop.1 (h n)
  let p : ℕ → ℕ := Nat.rec (N 0) (fun n z => z + 1 + N (n+1))
  have step (n : ℕ) : p (n+1) = p n + 1 + N (n+1) := rfl
  refine ⟨p,strictMono_nat_of_lt_succ (fun n => ?_),fun n m hm => hN n m (le_trans ?_ hm)⟩
  · rw [step]
    omega
  · cases n with
    | zero => exact le_rfl
    | succ n =>
      rw [step]
      omega

theorem threshold_diagonal {B : ℕ → Strong.Fixed α}
    (hx : Tendsto (fun m => (B m).ξ) atTop (𝓝 0))
    (hr : ∀ R : ℝ, 0 < R → ∀ᶠ m in atTop, Icc (-R) R ⊆ (B m).A)
    {ξ R : ℕ → ℝ} (hs : ∀ n, 0 < ξ n ∧ 0 < R n) :
    ∃ p : ℕ → ℕ, StrictMono p ∧ ∀ n m, p n ≤ m → atThreshold (B m) (ξ n) (R n) := by
  apply choose_late
  intro n
  filter_upwards [hx.eventually (gt_mem_nhds (hs n).1),hr _ (hs n).2] with m h₁ h₂
  exact ⟨h₁.le,h₂⟩

/-- A fixed error limit does not on its own control a prescribed vanishing
denominator at the same index. This is a scalar statement only. -/
theorem rate_separation :
    ∃ d : ℕ → ℝ, (∀ n, 0 < d n) ∧ Tendsto d atTop (𝓝 0) ∧
      ∀ e : ℕ → ℝ, (∀ᶠ n in atTop, d n ≤ e n) →
        ¬ Tendsto (fun n => e n / d n) atTop (𝓝 0) := by
  refine ⟨fun n => 1 / ((n:ℝ)+1),fun n => by positivity,
    tendsto_one_div_add_atTop_nhds_zero_nat,?_⟩
  intro e h he
  obtain ⟨n,hn,hg⟩ := (h.and (he.eventually (gt_mem_nhds zero_lt_one))).exists
  exact hg.not_ge ((one_le_div (by positivity)).mpr hn)

end Unified.Laplace30.ShortTransfer
