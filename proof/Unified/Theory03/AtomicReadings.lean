import Unified.Theory03.AtomicGap
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Topology.MetricSpace.Pseudo.Pi

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Unified.Theory03.Forward

variable {ι : Type*} [Fintype ι] {x l u : ι → ℝ} {η : FiniteMeasure ℝ}
    {b k γ c C D R ρ : ℝ}

/-- A point slot and one slot for each piece of its own cover. -/
abbrev AtomicIndex (l u : ι → ℝ) (b : ℝ) :=
  ι ⊕ (Σ i, Fin (gapCount (l i) (u i) b))

def atomicReads (x l u : ι → ℝ) (b k R : ℝ) (η : FiniteMeasure ℝ) :
    AtomicIndex l u b → ℝ :=
  Sum.elim (fun i => HeatStart.evolve η b (x i) / b ^ k)
    (fun ij => gapPair η b (gapWindow (l ij.1) (u ij.1) R b ij.2))

def atomicError (l u : ι → ℝ) (b k γ c C D : ℝ) (v : AtomicIndex l u b → ℝ) : ℝ :=
  ∑ i, (C * Real.exp (-c * v (.inl i) ^ (1-γ)) +
    ∑ j : Fin (gapCount (l i) (u i) b), D * b^(-k-1/2) * v (.inr ⟨i,j⟩))

theorem atomic_error_eq (x l u : ι → ℝ) (b k γ c C D R : ℝ) (η : FiniteMeasure ℝ) :
    atomicError l u b k γ c C D (atomicReads x l u b k R η) =
      ∑ i, (C * Real.exp (-c * (HeatStart.evolve η b (x i) / b^k) ^ (1-γ)) +
        ∑ j, D * b^(-k-1/2) * gapPair η b (gapWindow (l i) (u i) R b j)) := rfl

theorem continuous_atomicError (hg : γ < 1) :
    Continuous (atomicError l u b k γ c C D) := by
  unfold atomicError
  refine continuous_finsetSum _ fun i _ => Continuous.add ?_ ?_
  · exact continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
      ((Real.continuous_rpow_const (sub_pos.mpr hg).le).comp (continuous_apply (Sum.inl i : AtomicIndex l u b)))))
  refine continuous_finsetSum (f := fun (j : Fin (gapCount (l i) (u i) b))
    (v : AtomicIndex l u b → ℝ) => D * b^(-k-1/2) * v (.inr ⟨i,j⟩))
    Finset.univ fun j _ => ?_
  exact continuous_const.mul (continuous_apply (Sum.inr ⟨i,j⟩ : AtomicIndex l u b))

/-- Use a finite intersection of neighbourhoods. This also works for the
empty family, with no minimum over an empty set of site values. -/
theorem atomic_tolerance (hg : γ < 1) {v : AtomicIndex l u b → ℝ}
    (hv : ∀ i, 0 < v (.inl i)) (hs : atomicError l u b k γ c C D v < 1/4) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w : AtomicIndex l u b → ℝ,
      (∀ a, |w a - v a| < δ) →
      (∀ i, 0 < w (.inl i)) ∧ atomicError l u b k γ c C D w < 1/2 := by
  have hp : ∀ᶠ w in 𝓝 v, ∀ i, 0 < w (.inl i) :=
    eventually_all.mpr fun i =>
      (continuous_apply (Sum.inl i : AtomicIndex l u b)).continuousAt.eventually (lt_mem_nhds (hv i))
  have he : ∀ᶠ w in 𝓝 v, atomicError l u b k γ c C D w < 1/2 :=
    (continuous_atomicError hg).continuousAt.eventually (gt_mem_nhds (by linarith))
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (hp.and he)
  refine ⟨δ,hδ,fun w hw => hball (Metric.mem_ball.mpr ((dist_pi_lt_iff hδ).mpr ?_))⟩
  simpa only [Real.dist_eq] using hw

#check AtomicIndex
#print axioms AtomicIndex
#check atomicReads
#print axioms atomicReads
#check atomicError
#print axioms atomicError
#check atomic_error_eq
#print axioms atomic_error_eq
#check continuous_atomicError
#print axioms continuous_atomicError
#check atomic_tolerance
#print axioms atomic_tolerance
end Unified.Theory03.Forward
