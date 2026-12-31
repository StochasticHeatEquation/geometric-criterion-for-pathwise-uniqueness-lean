import Unified.DotTakeover.Ancestor.RawPhysicalShort30
import Unified.Laplace30.SmallErrors
import Unified.Laplace30.ThresholdLate

/-! A finite collection of ancestor windows at every stage of the given
mass floor. The thresholds are chosen before the regularization or pair. -/
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open Unified Unified.Local16 Unified.Local16.Strong
open Unified.Local16.Window05 (massPower)
open Unified.Laplace30 hiding State
open Unified.Laplace30.Coarse Unified.Laplace30.ShortTransfer
open Unified.DotTakeover.Occupation (OriginalRelativeShort)
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.AncestorThreshold30
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {α γ C : ℝ} {m₀ : ℕ → ℝ}

def h (i : ℕ) : ℝ := (1/2:ℝ)^i
def duration (i : ℕ) := (h (i+3)).toNNReal
def J (N : ℕ) (y : ℝ) := Metric.ball y (Real.sqrt (h N))
def η (α γ : ℝ) (N : ℕ) := h N ^ (massPower α γ)

theorem h_pos (i : ℕ) : 0 < h i := by unfold h; positivity
theorem h_dyadic (i : ℕ) : h i = (2:ℝ)^(-(i:ℝ)) := by
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast]
  simp [h,one_div]

theorem duration_pos (i : ℕ) : 0 < duration i := Real.toNNReal_pos.mpr (h_pos _)
theorem duration_real (i : ℕ) : (duration i : ℝ) = h (i+3) :=
  Real.coe_toNNReal _ (h_pos _).le
theorem η_pos (α γ : ℝ) (N : ℕ) : 0 < η α γ N :=
  Real.rpow_pos_of_pos (h_pos _) _

theorem ancestor_test (N : ℕ) (y : ℝ) (hy : |y| ≤ 1) :
    windowTest (J N y) (η α γ N) ∈ boxTests (1/η α γ N) 2 := by
  have hr : Real.sqrt (h N) ≤ 1 :=
    Real.sqrt_le_one.mpr (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
  refine ⟨window_test measurableSet_ball (η_pos _ _ _),?_⟩
  intro x hx
  apply indicator_of_notMem
  intro hi
  rw [J,Real.ball_eq_Ioo] at hi
  obtain ⟨lo,up⟩ := hi
  obtain ⟨yl,yu⟩ := abs_le.mp hy
  exact hx.not_ge (abs_le.mpr ⟨by linarith,by linarith⟩)

/-- A common regularization covers every N and i through stage n.
In particular this includes all i < N - 2 at the fixed terminal grid N. -/
def Stage (γ C e : ℝ) (n : ℕ) (B : Fixed α) : Prop :=
  ∀ N : ℕ, N ≤ n → ∀ i : ℕ, i ≤ n →
  ∀ Q : Terminal, SchemeTerminal.{u} (ofFixed B) γ (duration i) Q →
  ∀ y : ℝ, |y| ≤ 1 →
    OriginalRelativeShort Q (windowTest (J N y) (η α γ N))
      (h (i+3)) (massPower α γ) C e

/-- The choice is uniform over the positive mass floors. For each such
floor, the threshold sequences precede every admissible B and realization. -/
theorem thresholds (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ m₀ : ℕ → ℝ, (∀ n, 0 < m₀ n) →
    ∃ ξA M_A : ℕ → ℝ, (∀ n, 0 < ξA n ∧ 0 < M_A n) ∧
      ∀ n, ∀ B : Fixed α, atThreshold B (ξA n) (M_A n) →
      Stage.{u} γ C (smallError m₀ n) n B := by
  obtain ⟨C,hC,law,_⟩ := short_laplace_joint.{u} ha hg
  refine ⟨C,hC,?_⟩
  intro m₀ hm
  have all (n : ℕ) : ∃ ξ R : ℝ, 0 < ξ ∧ 0 < R ∧
      ∀ B : Fixed α, atThreshold B ξ R → Stage.{u} γ C (smallError m₀ n) n B := by
    let I := Fin (n+1) × Fin (n+1)
    let E : I → Regularization α → Prop := fun z r =>
      ∀ Q : Terminal, SchemeTerminal.{u} r γ (duration z.2.val) Q →
      ∀ y : ℝ, |y| ≤ 1 →
        OriginalRelativeShort Q (windowTest (J z.1.val y) (η α γ z.1.val))
          (h (z.2.val+3)) (massPower α γ) C (smallError m₀ n)
    have row (z : I) : ∃ ξ R : ℝ, 0 < ξ ∧ 0 < R ∧
        ∀ r : Regularization α, r.ξ ≤ ξ → Icc (-R) R ⊆ r.D → E z r := by
      obtain ⟨ξ,R,hξ,hR,H⟩ := law (duration z.2.val) (duration_pos _)
        (boxTests (1/η α γ z.1.val) 2) _ (fun _ hf => hf.1) (box_decay _ _)
        (smallError m₀ n) ((smallError_limits hm).1 n)
      refine ⟨ξ,R,hξ,hR,?_⟩
      intro r hr hd Q hQ y hy μ ν
      have w := H r hr hd Q hQ _ (ancestor_test z.1.val y hy) μ ν
      rw [power_eq,duration_real] at w
      exact w
    obtain ⟨ξ,R,hξ,hR,H⟩ := simultaneous_box E row
    refine ⟨ξ,R,hξ,hR,?_⟩
    intro B hb N hN i hi
    exact H (ofFixed B) hb.1 hb.2 (⟨N,Nat.lt_succ_of_le hN⟩,⟨i,Nat.lt_succ_of_le hi⟩)
  choose ξA M_A hξ hM H using all
  exact ⟨ξA,M_A,fun n => ⟨hξ n,hM n⟩,H⟩

/-- The comparison uses the actual mass lower bound, with no subsequence. -/
theorem error_ratio (hm : ∀ n, 0 < m₀ n) (n : ℕ) {M : ℝ} (hM : m₀ n ≤ M) :
    0 < smallError m₀ n / M ∧ smallError m₀ n / M ≤ 1 / ((n:ℝ)+1) := by
  have hp := (hm n).trans_le hM
  refine ⟨div_pos ((smallError_limits hm).1 n) hp,?_⟩
  rw [div_le_iff₀ hp,mul_comm _ M]
  exact mul_le_mul_of_nonneg_right ((min_le_left _ _).trans hM) (by positivity)

theorem error_tendsto (hm : ∀ n, 0 < m₀ n) {M : ℕ → ℝ} (hM : ∀ n, m₀ n ≤ M n) :
    Tendsto (fun n => smallError m₀ n / M n) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat
    (fun n => (error_ratio hm n (hM n)).1.le) (fun n => (error_ratio hm n (hM n)).2)


end Unified.AncestorThreshold30
