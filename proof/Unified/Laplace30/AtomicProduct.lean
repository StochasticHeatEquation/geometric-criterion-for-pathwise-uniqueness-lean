import Unified.Laplace30.OrderedContinuity
import Unified.Laplace30.AtomicStarts
import Unified.Laplace30.OrdinaryShort

/-! For a single fixed regularization and positive time, it suffices
to compare disjoint atomic inputs on alternating half-cells. -/
open MeasureTheory ProbabilityTheory Filter Set Real SheTheorem
open Unified.Local16 Unified.Local17.Physical
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Laplace30

universe u
set_option maxHeartbeats 1600000
variable {α γ L b : ℝ} {T : ℝ≥0} {r : Regularization α}
    {P : Terminal} {f : ℝ → ℝ}


def AtomicProduct (P : Terminal) (L M : ℝ) : Prop :=
  ∀ f : ℝ → ℝ, Test f L → Continuous f → HasCompactSupport f →
    ∀ n : ℕ, ∀ U V : Set ℝ, U.Finite → V.Finite → Disjoint U V →
    U ⊆ range (rounding n 0) → V ⊆ range (rounding n (1/2)) →
    ∀ μ ν : State, μ Uᶜ = 0 → ν Vᶜ = 0 → 0 < mass ν → mass ν < M →
    value P f μ * value P f ν ≤ value P f (μ+ν)

theorem AtomicProduct.small {M : ℝ} (hp : AtomicProduct P L M)
    (hs : SchemeTerminal.{u} r γ T P) (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (ht : 0 < T) : SmallProduct P L M := by
  intro f hf cf kf K hk μ ν hm hn hz hM
  have h := hs.continuous_value ha hg ht hf cf
  have um := weak_rounding (a := 0) (by simp) μ
  have vn := weak_rounding (a := 1/2) (by norm_num) ν
  refine le_of_tendsto_of_tendsto'
    (((h.tendsto μ).comp um).mul ((h.tendsto ν).comp vn))
    ((h.tendsto (μ+ν)).comp (um.add vn)) ?_
  intro n
  exact hp f hf cf kf n _ _ (rounding_finite n 0 hk) (rounding_finite n (1/2) hk)
    (rounding_disjoint n K) (image_subset_range _ _) (image_subset_range _ _) _ _
    (supported_rounding n 0 hk hm) (supported_rounding n (1/2) hk hn)
    (by rw [mass_rounding]; exact hz) (by rw [mass_rounding]; exact hM)

theorem AtomicProduct.borel {M : ℝ} (hp : AtomicProduct P L M)
    (hs : SchemeTerminal.{u} r γ T P) (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (ht : 0 < T) (hf : Test f L) (μ ν : State) (hm : mass ν < M) :
    value P f μ * value P f ν ≤ value P f (μ+ν) :=
  (hp.small hs ha hg ht).extend_test hs ⟨ha.1,ha.2,hg.1,hg.2⟩ ht hf μ ν hm

end Unified.Laplace30
