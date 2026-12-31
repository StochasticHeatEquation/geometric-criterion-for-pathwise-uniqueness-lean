import Unified.Theory11.StoppedAtomicObserved14

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace Topology
open SheTheorem Unified.Stable Unified.Tail Group13.Band Group13.Absorbing
open SHEG14.V8 SHEG14.Selected
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11

variable {Ω E : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {H : ℝ≥0 → Ω → ℝ → E}

/-- V8 noise-clock-proof. One integral is selected before its exponents and
conditioning times. All four clauses refer to the given probability space.
The ambient clause includes S = univ. The retained clause works when only
the restricted intensity is present. -/
theorem noise_clock_v8_stopped (T : ℝ≥0) (h : Pred F H) :
    ∃ (s : Set E) (b : HilbertBasis s ℝ E), s.Countable ∧
      (∀ (W : WhiteNoise P F) (hf : ∀ᵐ x ∂P, Unified.Tail.clock 2 0 T H x ≠ ∞),
        ∃ M, Walsh W b h hf M ∧
          (∀ q : ℝ, 1 ≤ q → SHEG14.V8.Result P F M H T 2 q (quadraticConstant q)) ∧
          ∀ J, Walsh W b h hf J → ∀ᵐ x ∂P, ∀ t, M t x = J t x) ∧
      (∀ (a : Index) (D : MarkedPRM a P F) (S : Set Point) (hS : MeasurableSet S),
        (∀ᵐ x ∂P, Unified.Tail.clock a.val 0 T H x ≠ ∞) →
        ∃ M, Jump b D H 0 T S M ∧ (Restricted.ofDriver D hS).IsJump b H 0 T M ∧
          (∀ q : ℝ, 1 ≤ q → q < a.val → SHEG14.V8.Result P F M H T a.val q (poissonConstant a q)) ∧
          ∀ J, Jump b D H 0 T S J → ∀ᵐ x ∂P, ∀ t, M t x = J t x) ∧
      (∀ (a : Index) (S : Set Point) (R : Restricted a S P F),
        (∀ᵐ x ∂P, Unified.Tail.clock a.val 0 T H x ≠ ∞) →
        ∃ M, R.IsJump b H 0 T M ∧
          (∀ q : ℝ, 1 ≤ q → q < a.val → SHEG14.V8.Result P F M H T a.val q (poissonConstant a q)) ∧
          ∀ J, R.IsJump b H 0 T J → ∀ᵐ x ∂P, ∀ t, M t x = J t x) ∧
      (∀ (n : ℕ), 0 < n → ∀ N : Ω → Measure Point, Observed (SHEG14.Selected.rate n) P F N →
        (∀ᵐ x ∂P, Unified.Tail.clock 2 0 T H x ≠ ∞) →
        ∃ M, Adapted F M ∧ (∀ x, IsCadlag (fun t => M t x)) ∧
          HilbertRead n P N b H T M ∧ VectorLimit P n N H T M ∧
          SHEG14.V8.Result P F M H T 2 1 (quadraticConstant 1) ∧
          (∀ (r : ℝ≥0) (G : Set Ω), MeasurableSet[F r] G →
            SHEClosed.Conditional.StoppedL2 (P.restrict G) (maximum r T M)
              (Unified.Tail.clock 2 r T H)) ∧
          (∀ (r : ℝ≥0) (G : Set Ω), MeasurableSet[F r] G → ∀ (l : ℝ), 0 < l →
            SHEG14.StoppedSquare.StopData (P.restrict G) (maximum r T M)
              (Unified.Tail.clock 2 r T H)
              (SHEG14.StoppedSquare.stopY H M r T l) (SHEG14.StoppedSquare.stopZ H M r T l) l) ∧
          ∀ J, VectorLimit P n N H T J → ∀ᵐ x ∂P, ∀ t, M t x = J t x) := by
  obtain ⟨s,b,hs,hW,hD,hR,hN⟩ := noise_clock_v8 (P:=P) T h
  refine ⟨s,b,hs,hW,hD,hR,?_⟩
  intro n hn N g hf
  obtain ⟨M,ha,hc,i,u,he,huniq⟩ := hN n hn N g hf
  refine ⟨M,ha,hc,i,u,he,?_,?_,huniq⟩
  · intro r G hG
    exact SHEG14.StoppedSquare.observed_stopped_L2 hn g h hf u hG
  · intro r G hG l hl
    exact SHEG14.StoppedSquare.observed_stop_data hn g h hf u ha hc hG l hl

end Unified.Theory11
#check @Unified.Theory11.noise_clock_v8_stopped
#print axioms Unified.Theory11.noise_clock_v8_stopped
