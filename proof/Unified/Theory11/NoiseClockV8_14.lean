import Unified.DotTakeover.V21Noise.Base
import Unified.Theory11.OriginalWindow14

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
theorem noise_clock_v8 (T : ℝ≥0) (h : Pred F H) :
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
          ∀ J, VectorLimit P n N H T J → ∀ᵐ x ∂P, ∀ t, M t x = J t x) := by
  obtain ⟨s,hs,⟨b⟩⟩ := basis_exists E
  letI : Countable s := hs.to_subtype
  refine ⟨s,b,hs,?_,?_,?_,?_⟩
  · intro W hf
    obtain ⟨M,j⟩ := Unified.Tail.walsh_exists b W h hf
    exact ⟨M,j,fun _ hq => white_bound j hq,fun _ k => j.unique k⟩
  · intro a D S hS hf
    obtain ⟨M,j⟩ := Unified.Tail.jump_exists b D h hS hf
    exact ⟨M,j,(SHEG14.V8.ambient_band_iff (D := D) (b := b) hS h hf).mpr j,
      fun _ hq hqa => stable_bound j h hf hS hq hqa,fun _ k => j.unique k⟩
  · intro a S R hf
    obtain ⟨M,j⟩ := R.jump_exists b h hf
    exact ⟨M,j,fun _ hq hqa => retained_bound j h hf hq hqa,
      fun _ k => j.unique k h hf⟩
  · exact fun _ hn _ g hf => SHEG14.V8.atomic_exists b hn g h hf

/-- Two ways of presenting the stable data directly as random measures.
In the second case there is no ambient driver argument. -/
theorem noise_clock_raw_stable (T : ℝ≥0) (h : Pred F H) (a : Index)
    (hf : ∀ᵐ x ∂P, Unified.Tail.clock a.val 0 T H x ≠ ∞) :
    ∃ (s : Set E) (b : HilbertBasis s ℝ E), s.Countable ∧
      (∀ (N : Ω → Measure Point) (g : Observed (intensity a) P F N),
        g.fullDriver.N = N ∧ ∀ (S : Set Point) (hS : MeasurableSet S),
          ∃ M, Jump b g.fullDriver H 0 T S M ∧
            (Restricted.ofDriver g.fullDriver hS).IsJump b H 0 T M ∧
            ∀ q : ℝ, 1 ≤ q → q < a.val →
              SHEG14.V8.Result P F M H T a.val q (poissonConstant a q)) ∧
      (∀ (S : Set Point) (hS : MeasurableSet S) (N : Ω → Measure Point)
        (g : Observed ((intensity a).restrict S) P F N),
        (g.bandDriver hS).N = N ∧ ∃ M, (g.bandDriver hS).IsJump b H 0 T M ∧
          ∀ q : ℝ, 1 ≤ q → q < a.val →
            SHEG14.V8.Result P F M H T a.val q (poissonConstant a q)) := by
  obtain ⟨s,b,hs,_,full,band,_⟩ := noise_clock_v8 (P:=P) T h
  refine ⟨s,b,hs,?_,?_⟩
  · intro N g
    refine ⟨rfl,?_⟩
    intro S hS
    obtain ⟨M,j,k,hq,_⟩ := full a g.fullDriver S hS hf
    exact ⟨M,j,k,hq⟩
  · intro S hS N g
    obtain ⟨M,j,hq,_⟩ := band a S (g.bandDriver hS) hf
    exact ⟨rfl,M,j,hq⟩

end Unified.Theory11
