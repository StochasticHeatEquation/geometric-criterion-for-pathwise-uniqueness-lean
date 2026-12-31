import Unified.Theory03.AtomicWeights
import Unified.Theory08.ZoomInputs
import Mathlib.Topology.Algebra.Group.Pointwise

open MeasureTheory Set Filter SheTheorem
open scoped ContDiff Topology
noncomputable section

namespace Unified.Theory08
open Theory03.Forward

variable {ι : Type*} [Fintype ι] {b k γ c C D R : ℝ} {x l u : ι → ℝ}

namespace ZoomHeat

/-- The exact open enlargement from difference-survival. If the
enlargement is empty there are no extra endpoint conditions. -/
theorem gap_window {s t : ℝ} (R b : ℝ) (j : Fin (gapCount s t b)) :
    MeasurableSet (gapWindow s t R b j) ∧ Bornology.IsBounded (gapWindow s t R b j) := by
  refine ⟨(show IsOpen (gapWindow s t R b j) from isOpen_Ioo.add_left).measurableSet, ?_⟩
  refine (Metric.isBounded_Icc (s + j.val * Real.sqrt b + -(4*R*Real.sqrt b))
    (t + 4*R*Real.sqrt b)).subset ?_
  rintro y ⟨v,hv,w,hw,rfl⟩
  exact ⟨add_le_add hv.1 hw.1.le, add_le_add (hv.2.trans (min_le_left _ _)) hw.2.le⟩

theorem window_read (ξ : FiniteMeasure ℝ) (hb : 0 < b) (k : ℝ)
    {A : Set ℝ} (m : MeasurableSet A) (hA : Bornology.IsBounded A) :
    Gaussian.pair (state ξ b k 0) (fun z => ∫ y in coord b 0 '' A, heatKernel 1 (y-z)) =
      b ^ (-k-1/2) * gapPair ξ b A := by
  refine (window_pair ξ hb k 0 m hA).trans (congrArg (b ^ (-k-1/2) * ·) ?_)
  unfold gapPair
  apply integral_congr_ae
  filter_upwards with z
  apply integral_congr_ae
  filter_upwards with y
  rw [← neg_sub z y,heatKernel_neg]

/-- No padding. Each point is followed in the index type by its own
dependent collection of window slots, numbered by atomicEnumeration. -/
def atomicTest (x l u : ι → ℝ) (b R : ℝ)
    (a : Fin (Fintype.card (AtomicIndex l u b))) : ℝ → ℝ :=
  Sum.elim (fun i z => heatKernel 1 (coord b 0 (x i) - z))
    (fun ij z => ∫ y in coord b 0 '' gapWindow (l ij.1) (u ij.1) R b ij.2,
      heatKernel 1 (y-z)) ((atomicEnumeration l u b).symm a)

theorem empty_card [IsEmpty ι] (l u : ι → ℝ) (b : ℝ) :
    Fintype.card (AtomicIndex l u b) = 0 := by
  apply Fintype.card_eq_zero_iff.mpr
  constructor
  rintro (i | ⟨i,j⟩) <;> exact isEmptyElim i

end ZoomHeat

open ZoomHeat

/-- The same finite test vector works for every physical state. In the
window coordinates the zoom mass already supplies the survival factor. -/
theorem atomic_zoom_test_family (x l u : ι → ℝ) (hb : 0 < b) (k R : ℝ) :
    let e := atomicEnumeration l u b
    let f := atomicTest x l u b R
    (∀ a, ZoomHeatTest (f a)) ∧
    ∀ ξ : FiniteMeasure ℝ,
      (∀ i, Gaussian.pair (state ξ b k 0) (f (e (.inl i))) =
        b ^ (-k) * HeatStart.evolve ξ b (x i)) ∧
      (∀ i j, Gaussian.pair (state ξ b k 0) (f (e (.inr ⟨i,j⟩))) =
        b ^ (-k-1/2) * gapPair ξ b (gapWindow (l i) (u i) R b j)) := by
  intro e f
  constructor
  · intro a
    obtain ⟨i,rfl⟩ := e.surjective a
    simp only [f,atomicTest,e,Equiv.symm_apply_apply]
    cases i with
    | inl i => exact zoom_heat_ratio_tail.1 _
    | inr ij =>
      obtain ⟨m,hA⟩ := gap_window (s := l ij.1) (t := u ij.1) R b ij.2
      exact scaled_window hb 0 m hA
  intro ξ
  constructor
  · intro i
    simp only [f,atomicTest,e,Equiv.symm_apply_apply,Sum.elim_inl,Gaussian.pair]
    exact point_pair ξ hb k 0 (x i)
  intro i j
  simp only [f,atomicTest,e,Equiv.symm_apply_apply,Sum.elim_inr]
  obtain ⟨m,hA⟩ := gap_window (s := l i) (t := u i) R b j
  exact window_read ξ hb k m hA

end Unified.Theory08
