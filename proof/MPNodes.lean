import MPPast
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
namespace AnyRank.MP
open Unified Unified.Conv Unified.Theory10 Unified.Group16Stop
open Delayed
set_option maxHeartbeats 1600000

open SheTheorem Unified.Couple.Lip
open OrderChain.Rank (H)
open scoped AnyRank.Stability

def δ := width 0
def low (n : ℕ) (j : ℤ) := ((j:ℝ)-1) * δ n
def high (n : ℕ) (j : ℤ) := (j:ℝ) * δ n
def ix (n : ℕ) (r : ℝ) := ⌈r / δ n⌉
lemma dp (n : ℕ) : 0 < δ n := pos le_rfl n

lemma pick (n : ℕ) (r : ℝ) (j : ℤ) :
    ix n r = j ↔ r ∈ Ioc (low n j) (high n j) := by
  rw [ix, Int.ceil_eq_iff,lt_div_iff₀ (dp n),div_le_iff₀ (dp n)]
  rfl

lemma close (n : ℕ) (r : ℝ) : |low n (ix n r) - r| ≤ δ n := by
  have h := (pick n r _).mp rfl
  rw [abs_of_neg (sub_neg.mpr h.1)]
  unfold low
  linarith [show r ≤ (ix n r : ℝ) * δ n from h.2]

