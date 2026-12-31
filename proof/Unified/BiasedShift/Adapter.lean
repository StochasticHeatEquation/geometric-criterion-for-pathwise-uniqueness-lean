import Unified.BiasedShift.Scope

noncomputable section
set_option maxHeartbeats 400000
open MeasureTheory Set Filter Topology SheTheorem ProbabilityTheory
open scoped NNReal ENNReal Topology RealInnerProductSpace Unified.Theory15.AfterCut
namespace Unified.BiasedShift
open Unified.Local16 ClockRoot Window05
open Unified.Theory15.AfterCut SHEG14.SharpWeighted

universe u
variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {F : Filtration ℝ≥0 mΩ}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] {α : ℝ}

def OriginalHilbertIntegral (d : Driver P F α) {E' ι : Type*}
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [CompleteSpace E']
    [MeasurableSpace E'] [BorelSpace E'] [SecondCountableTopology E'] [Countable ι]
    (b : HilbertBasis ι ℝ E') (r T : ℝ≥0)
    (H : ℝ≥0 → Ω → ℝ → E') (N : ℝ≥0 → Ω → E') : Prop :=
  match d with
  | .white W => ∃ (p : Unified.Tail.Pred F H) (hf : ∀ᵐ ω ∂P, Unified.Tail.clock 2 r T H ω ≠ ∞),
      Unified.Tail.Walsh W b p hf N
  | .marked (δ:=a) D => Unified.Tail.Jump b D H r T univ N

def OriginalHilbertTail (d : Driver P F α) (Q : Measure Ω) (R : ℝ≥0 → Ω → ℝ → ℝ) (C : ℝ) : Prop :=
  ∀ {E' ι : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [CompleteSpace E']
    [MeasurableSpace E'] [BorelSpace E'] [SecondCountableTopology E'] [Countable ι],
    ∀ (b : HilbertBasis ι ℝ E') (r T : ℝ≥0) (σ : Ω → ℝ≥0)
    (H : ℝ≥0 → Ω → ℝ → E') (N : ℝ≥0 → Ω → E') (B A l : ℝ),
    r < T → T ≤ 2 →
    IsStoppingTime F (fun ω => (σ ω : WithTop ℝ≥0)) →
    (∀ ω, r ≤ σ ω ∧ σ ω ≤ T) → Unified.Tail.Pred F H →
    SupportStopped r σ H → OriginalHilbertIntegral d b r T H N →
    0 ≤ B → 0 ≤ A → 0 < l →
    (∀ᵐ ω ∂Q, Unified.Tail.clock α r T H ω ≤ ENNReal.ofReal B) →
    (∀ᵐ ω ∂Q, Unified.Tail.clock α r (σ ω) R ω ≤ ENNReal.ofReal A) →
    ∀ S : Set Ω, MeasurableSet[F r] S →
      Q (S ∩ {ω | ∃ t ∈ Icc r T, l < ‖N t ω‖}) ≤ ENNReal.ofReal (C*tailBudget α l B A)*Q S

def OriginalScalarTail (d : Driver P F α) (Q : Measure Ω) (R : ℝ≥0 → Ω → ℝ → ℝ) (C : ℝ) : Prop :=
  ∀ (r T : ℝ≥0) (σ : Ω → ℝ≥0) (H : ℝ≥0 → Ω → ℝ → ℝ) (I : ℝ≥0 → Ω → ℝ)
    (B A l : ℝ), r < T → T ≤ 2 →
    IsStoppingTime F (fun ω => (σ ω : WithTop ℝ≥0)) →
    (∀ ω, r ≤ σ ω ∧ σ ω ≤ T) → Unified.Tail.Pred F H →
    SupportStopped r σ H → Window05.Integral d H I → (∀ᵐ ω ∂Q, I r ω = 0) →
    0 ≤ B → 0 ≤ A → 0 < l →
    (∀ᵐ ω ∂Q, Unified.Tail.clock α r T H ω ≤ ENNReal.ofReal B) →
    (∀ᵐ ω ∂Q, Unified.Tail.clock α r (σ ω) R ω ≤ ENNReal.ofReal A) →
    ∀ G : Set Ω, MeasurableSet[F r] G →
      Q (G ∩ {ω | ∃ t ∈ Icc r T, l < |I t ω|}) ≤ ENNReal.ofReal (C*tailBudget α l B A)*Q G

theorem PulledHilbert.original_integral {d : Driver P F α} {r s δ : ℝ≥0}
    {G : ℝ≥0 → Ω → ℝ → E 0 δ} {N : ℝ≥0 → Ω → E 0 δ}
    (hN : PulledHilbert d r s δ G N) :
    OriginalHilbertIntegral d (basis 0 δ) r (time r s δ) (restoreH r s δ α G) N := by
  cases d <;> exact hN

/-- Standard L28 integration entry. A single arbitrary separable Hilbert
tail theorem plus the actual original scalar specialization instantiates
the entire biased-shift client. No weighted or segment assumptions are
required of the L28 theorem itself. -/
theorem compensatedTail_of_original {d : Driver P F α} {Q : Measure Ω}
    {R : ℝ≥0 → Ω → ℝ → ℝ} {C : ℝ}
    (hscalar : OriginalScalarTail d Q R C) (hvec : OriginalHilbertTail.{u,0,0} d Q R C) :
    CompensatedTail d Q R C := by
  refine ⟨hscalar,?_⟩
  intro r s δ σ G N B A l hrt hT hσ hσle hG hsup hN hB hA hl hclock hRclock S hS
  unfold OriginalHilbertTail at hvec
  have hI := PulledHilbert.original_integral (d := d) (r := r) (s := s) (δ := δ) hN
  exact hvec (basis 0 δ) r (time r s δ) σ (restoreH r s δ α G) N B A l hrt hT hσ hσle hG hsup
    hI hB hA hl hclock hRclock S hS

#print axioms compensatedTail_of_original
end Unified.BiasedShift
