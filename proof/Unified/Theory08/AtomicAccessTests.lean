import Unified.Theory08.AtomicAccessBridge

open MeasureTheory ProbabilityTheory Set SheTheorem
open scoped NNReal ENNReal ContDiff
noncomputable section
namespace Unified.Theory08
open Local17.Physical Theory03.Forward ZoomHeat

namespace AtomicAccess

variable {m : ℕ} {x l u : Fin m → ℝ} {η : FM} {b k γ c C D R : ℝ}

/-- Same b and same finite cover for the target and for every physical
state in the pullback. The wide coordinate bounds no unweighted mass. -/
theorem local_tests [Nonempty (Fin m)]
    (hat : η.toMeasure = ∑ i, Measure.dirac (x i)) (hne : η ≠ 0)
    (hb : 0 < b) (hg : γ < 1)
    (small : ∑ i, (C * Real.exp (-c * (HeatStart.evolve η b (x i) / b^k) ^ (1-γ)) +
          ∑ j, D * b^(-k-1/2) * gapPair η b (gapWindow (l i) (u i) R b j)) < 1/4) :
    let π : State := ⟨focus b k 0 η, Local17.Rescale.focusNonzero hb k 0 hne⟩
    ∃ (g : Fin (Fintype.card (AtomicIndex l u b)) → ℝ → ℝ) (δ : ℝ),
      0 < δ ∧ δ ≤ 1 ∧ (∀ a, Gaussian.IsTest (g a)) ∧
      let O := focus b k 0 ⁻¹' neighborhood g π δ
      MeasurableSet O ∧ η ∈ O ∧ ∀ ξ ∈ O,
        (∀ i, 0 < HeatStart.evolve ξ b (x i)) ∧
        ∑ i, (C * Real.exp (-c * (HeatStart.evolve ξ b (x i) / b^k) ^ (1-γ)) +
          ∑ j, D * b^(-k-1/2) * gapPair ξ b (gapWindow (l i) (u i) R b j)) < 1/2 := by
  intro π
  let e := atomicEnumeration l u b
  let f := atomicTest x l u b R
  obtain ⟨hf,read⟩ := atomic_zoom_test_family x l u hb k R
  obtain ⟨_,g,δ,hd,hd1,test,meas,mem,near⟩ :=
    Local19.atomic_weighted_neighbourhood (x := x) (l := l) (u := u) (R := R)
      (k := k) (c := c) (C := C) (D := D) hat hb hg small e f
      (fun a => (hf a).1) (fun a => abs_tail (hf a)) (read η).1 (read η).2
  refine ⟨g,δ,hd,hd1,test,?_⟩
  rw [test_set_eq]
  refine ⟨(focus_meas b k 0) meas,mem,?_⟩
  intro ξ hξ
  obtain ⟨_,positive,budget⟩ := near (state ξ b k 0) hξ
  obtain ⟨hp,hw⟩ := read ξ
  have point (i : Fin m) :
      Gaussian.pair (state ξ b k 0) (f (e (.inl i))) = HeatStart.evolve ξ b (x i) / b^k := by
    exact (hp i).trans (by rw [Real.rpow_neg hb.le,div_eq_mul_inv,mul_comm])
  refine ⟨fun i => ?_,?_⟩
  · exact pos_of_mul_pos_right ((positive i).trans_eq (hp i)) (Real.rpow_pos_of_pos hb _).le
  have window : ∀ i j, Gaussian.pair (state ξ b k 0) (f (e (.inr ⟨i,j⟩))) =
      b ^ (-k-1/2) * gapPair ξ b (gapWindow (l i) (u i) R b j) := hw
  simpa only [point,window,mul_assoc] using budget

end AtomicAccess
end Unified.Theory08
