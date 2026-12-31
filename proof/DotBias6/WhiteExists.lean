import DotBias6.MarkedExists
open Theory05.Walsh Theory05.Levy
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open SheTheorem Unified Unified.Local16 Unified.Couple
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual.Tight.Series (WhitePath)
open scoped NNReal ENNReal
noncomputable section
namespace DotBias6

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {W : WhiteNoise P F} {c : Scheme 2} {γ d : ℝ} {s t T : ℝ≥0}

open SHEClosed.Actual
variable {ξ : ℝ} {A : Set ℝ} {hξ : 0 < ξ} {hI : A.OrdConnected}
  {hB : (2:ℝ) < 2 → Bornology.IsBounded A} {hFull : (2:ℝ) = 2 → A = univ}


open Theory05.Walsh.Grid
variable {σ : Ω → WithTop ℝ≥0}

variable {H J : Theory05.Walsh.Field Ω} {ι : ℕ}


open scoped RealInnerProductSpace
variable {r V : ℝ≥0} {G : Set Ω} {Q : Measure Ω} {R : Theory05.Walsh.Field Ω}
  {E κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [Countable κ]
  {K : ℝ≥0 → Ω → ℝ → E} {N : ℝ≥0 → Ω → E}
  {a B : ℝ} {τ b : Ω → ℝ≥0}

theorem white_tail_exists
    (hx : WhitePath W (.regularized ξ hξ A hI hB hFull) γ μ X u)
    (hy : WhitePath W (.regularized ξ hξ A hI hB hFull) γ ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d) (T : ℝ≥0)
    (e : HilbertBasis κ ℝ E) (hr : r ≤ V) (hv : V ≤ T)
    (hs : IsStoppingTime F (fun ω => (b ω : WithTop ℝ≥0)))
    (ht : ∀ ω, b ω ≤ V) (h : Tail.Pred F K)
    (hB' : 0 ≤ B) (ha : 0 ≤ a)
    (hb : ∀ᵐ ω ∂Bias.law P (ratio X Y d) T, Tail.clock 2 r (b ω) K ω ≤ ENNReal.ofReal B)
    (hA : ∀ᵐ ω ∂Bias.law P (ratio X Y d) T,
      Tail.clock 2 r (b ω) (whiteRelative A ξ γ X Y u v) ω ≤ ENNReal.ofReal a) :
    let Q := Bias.law P (ratio X Y d) T
    ∃ (H' : ℝ≥0 → Ω → ℝ → E) (N : ℝ≥0 → Ω → E) (hp : Tail.Pred F H')
      (hf : ∀ ω, Tail.clock 2 r V H' ω ≠ ∞),
      (∀ᵐ ω ∂Q, ∀ s y, H' s ω y = stopVector (fun z => ↑(b z)) K s ω y) ∧
      Tail.Walsh W e hp (Eventually.of_forall hf) N ∧ ConditionalPeak Q F 2 B a r V N := by
  intro Q
  obtain ⟨H',hp,hz,hf,heq,hc⟩ := capped_stopped_field h hs ht
    (by norm_num : (0:ℝ) < 2) ENNReal.ofReal_ne_top hb
  obtain ⟨N,hi⟩ := Tail.walsh_exists e W hp (Eventually.of_forall hf)
  refine ⟨H',N,hp,hf,heq,hi,fun l hl G hG => ?_⟩
  rw [tailFactor_white]
  exact white_path_compensated_tail hx hy ho hd he T e hr hv hp (Eventually.of_forall hf)
    hz hi ha hB' hl hA hc G hG

#print axioms white_tail_exists
end DotBias6
