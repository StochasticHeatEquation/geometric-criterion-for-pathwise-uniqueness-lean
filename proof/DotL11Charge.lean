import DotL11Cells
import DotL11Vitali

open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open Unified Unified.Local16 Unified.Laplace30 Unified.Laplace30.Coarse
open scoped NNReal ENNReal Topology
noncomputable section
namespace DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
universe u
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
local instance : BorelSpace Unified.Laplace30.State := Unified.Theory15.stateBorel

variable {α γ K e R δ : ℝ} {T : ℝ≥0} {r : Regularization α}
    {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {D : ClockRoot.Driver P F α} {X : Paths.Process Ω} {a : Paths.Field Ω}
    {μ : Unified.Laplace30.State}


variable {s t : ℝ≥0}

/-- The mesh includes both endpoints. Repeated times and zero length are allowed. -/
structure TimeGrid (s t : ℝ≥0) where
  count : ℕ
  node : ℕ → ℝ≥0
  first : node 0 = s
  last : node count = t
  ordered : ∀ i, i < count → node i ≤ node (i+1)

namespace TimeGrid

def left (p : TimeGrid s t) (i : Fin p.count) := p.node i.val
def right (p : TimeGrid s t) (i : Fin p.count) := p.node (i.val + 1)

lemma le_node (p : TimeGrid s t) (k : ℕ) (hk : k ≤ p.count) : s ≤ p.node k := by
  induction k with
  | zero => exact p.first.ge
  | succ k ih => exact (ih (Nat.le_of_succ_le hk)).trans (p.ordered k hk)

lemma node_le (p : TimeGrid s t) (k : ℕ) (hk : k ≤ p.count) : p.node k ≤ t := by
  induction hk using Nat.decreasingInduction with
  | self => exact p.last.le
  | of_succ i hi ih => exact (p.ordered i hi).trans ih

lemma telescope (p : TimeGrid s t) (x : ℝ≥0 → ℝ) :
    (∑ i, (x (p.right i) - x (p.left i))) = x t - x s := by
  change (∑ i : Fin p.count, (x (p.node (i.val+1)) - x (p.node i.val))) = _
  rw [Fin.sum_univ_eq_sum_range (fun i => x (p.node (i+1)) - x (p.node i))]
  simpa only [p.first,p.last] using Finset.sum_range_sub (fun i => x (p.node i)) p.count

end TimeGrid

/-- Argument of the exponential at a stopped observation. -/
def level (K e R δ : ℝ) (T : ℝ≥0) (X : Paths.Process Ω) (a : Paths.Field Ω)
    (n : ℕ) (t : ℝ≥0) (ω : Ω) :=
  let u := min t (cut a T n ω)
  obs (V K e R ((T:ℝ)+δ-u)) (X u ω)

def charge (r : Regularization α) (γ K e R δ : ℝ) (T : ℝ≥0) (X : Paths.Process Ω)
    (a : Paths.Field Ω) (n : ℕ) (t : ℝ≥0) (ω : Ω) :=
  ∫ v in Ioc ((T:ℝ)+δ-t) ((T:ℝ)+δ), stoppedRate r γ K e R δ T X a (cut a T n) v ω

omit m in
theorem centered_eq (ht : t ≤ T) (n : ℕ) (ω : Ω) :
    centered r γ K e R δ T μ X a n t ω =
      Real.exp (-level K e R δ T X a n t ω) -
        Unified.Laplace30.payoff (V K e R ((T:ℝ)+δ)) μ - charge r γ K e R δ T X a n t ω := by
  simp only [centered,centeredStop,min_eq_left ht,Unified.Laplace30.Coarse.stoppedValue,
    sub_sub_cancel,Real.toNNReal_coe,level,Unified.Laplace30.payoff,charge]

/-- Linear part and the exact convex remainder, kept separate also for jumps. -/
def linearPart (p : TimeGrid s t) (x : ℝ≥0 → Ω → ℝ) (ω : Ω) :=
  ∑ i, -Real.exp (-x (p.left i) ω) * (x (p.right i) ω - x (p.left i) ω)

def nonlinearPart (p : TimeGrid s t) (x : ℝ≥0 → Ω → ℝ) (ω : Ω) :=
  ∑ i, (Real.exp (-x (p.right i) ω) - Real.exp (-x (p.left i) ω) +
    Real.exp (-x (p.left i) ω) * (x (p.right i) ω - x (p.left i) ω))

omit m in
theorem parts_eq (p : TimeGrid s t) (x : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    linearPart p x ω + nonlinearPart p x ω = Real.exp (-x t ω) - Real.exp (-x s ω) := by
  rw [linearPart,nonlinearPart,← Finset.sum_add_distrib,
      ← p.telescope (fun v => Real.exp (-x v ω))]
  exact Finset.sum_congr rfl fun i _ => by ring

omit m in
theorem nonlinear_nonneg (p : TimeGrid s t) (x : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    0 ≤ nonlinearPart p x ω := by
  apply Finset.sum_nonneg
  intro i _
  set y := x (p.right i) ω
  set z := x (p.left i) ω
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (z-y)) (Real.exp_pos (-z)).le
  rw [← Real.exp_add,show -z+(z-y) = -y by ring] at h
  linarith only [h]

omit m in
theorem actual_split (p : TimeGrid s t) (hst : s ≤ t) (ht : t ≤ T) (n : ℕ) (ω : Ω) :
    centered r γ K e R δ T μ X a n t ω - centered r γ K e R δ T μ X a n s ω =
      linearPart p (level K e R δ T X a n) ω + nonlinearPart p (level K e R δ T X a n) ω -
      (charge r γ K e R δ T X a n t ω - charge r γ K e R δ T X a n s ω) := by
  rw [centered_eq ht,centered_eq (hst.trans ht),parts_eq]
  ring

end DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
end
