import DotBias6.TailFactor
open MeasureTheory ProbabilityTheory Set Filter Topology
open Unified Unified.Stable Unified.Stable.Laplace Unified.Local16 Unified.Tail Unified.BridgeScale
open scoped NNReal ENNReal RealInnerProductSpace Classical
noncomputable section
namespace DotBias6

open Unified.Couple
open SHEClosed.Actual.Tight.Series (MarkedPath)
variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} {a : Index}
  {P Q : Measure Ω} {R : Ω → ℝ≥0 → ℝ → ℝ} {r v T : ℝ≥0}
  {G : Set Ω} {g : Ω × Point → ℝ} {I : ℝ≥0 → Ω → ℝ} {l : ℝ}
  {A B : ℝ≥0∞}

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
  {D : MarkedPRM a P F}

variable {X Y : Paths.Process Ω} {Z L K : ℝ≥0 → Ω → ℝ}

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [Countable ι]

def ConditionalPeak {E : Type*} [NormedAddCommGroup E] (Q : Measure Ω)
    (F : Filtration ℝ≥0 m) (α B A : ℝ) (r v : ℝ≥0) (N : ℝ≥0 → Ω → E) : Prop :=
  ∀ l : ℝ, 0 < l → ∀ G : Set Ω, MeasurableSet[F r] G →
    Q (G ∩ {ω | ∃ t ∈ Icc r v, l < ‖N t ω‖}) ≤
      ENNReal.ofReal (tailFactor α * budget α l B A) * Q G

theorem marked_tail_exists
    {u w : Paths.Field Ω} {μ ν : FiniteMeasure ℝ} {U : Set ℝ} {ξ γ d : ℝ}
    {hξ : 0 < ξ} {hI : U.OrdConnected} {hBd : a.val < 2 → Bornology.IsBounded U}
    {hFull : a.val = 2 → U = univ}
    (hx : MarkedPath D (.regularized ξ hξ U hI hBd hFull) γ μ X u)
    (hy : MarkedPath D (.regularized ξ hξ U hI hBd hFull) γ ν Y w)
    (ho : ∀ᵐ ω ∂P, ∀ t, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d)
    (T : ℝ≥0) (b : HilbertBasis ι ℝ E)
    {σ : Ω → ℝ≥0} {H : ℝ≥0 → Ω → ℝ → E} {S : Set Point}
    (hr : r ≤ v) (hv : v ≤ T)
    (hs : IsStoppingTime F (fun ω => (σ ω : WithTop ℝ≥0)))
    (ht : ∀ ω, σ ω ≤ v) (h : Tail.Pred F H) (hS : MeasurableSet S)
    {B A : ℝ} (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hb : ∀ᵐ ω ∂Bias.law P (ratio X Y d) T, Tail.clock a.val r (σ ω) H ω ≤ ENNReal.ofReal B)
    (ha : ∀ᵐ ω ∂Bias.law P (ratio X Y d) T,
      Tail.clock a.val r (σ ω) (fun s ω y => relative U ξ γ X Y u w ω s y) ω ≤ ENNReal.ofReal A) :
    let Q := Bias.law P (ratio X Y d) T
    ∃ H' N, Tail.Pred F H' ∧ (∀ ω, Tail.clock a.val r v H' ω ≠ ∞) ∧
      (∀ᵐ ω ∂Q, ∀ s y, H' s ω y = stopVector (fun z => ↑(σ z)) H s ω y) ∧
      Tail.Jump b D H' r v S N ∧ ConditionalPeak Q F a.val B A r v N := by
  intro Q
  obtain ⟨H',hp,hz,hf,heq,hc⟩ := capped_stopped_field h hs ht
    (zero_lt_one.trans a.property.1) ENNReal.ofReal_ne_top hb
  obtain ⟨N,hi⟩ := Tail.jump_exists b D hp hS (Eventually.of_forall hf)
  refine ⟨H',N,hp,hf,heq,hi,fun l hl G hG => ?_⟩
  have mc := marked_mass_change hx hy ho hd he T
  rw [tailFactor_stable]
  exact (original_marked_hilbert mc b hr hv ht hp hz hi hc ha).real
    (biasTailConstant_finite a).ne a.property.1 hB hA hl G hG

#print axioms marked_tail_exists
end DotBias6
