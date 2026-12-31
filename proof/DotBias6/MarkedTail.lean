import DotBias6.HilbertQ
import DotBias6.QScalar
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

theorem original_marked_hilbert
    (mc : StableMassChange D X Y T Z (Bias.law P Z T) R L K)
    (b : HilbertBasis ι ℝ E) {H : ℝ≥0 → Ω → ℝ → E} {N : ℝ≥0 → Ω → E}
    {σ : Ω → ℝ≥0} {S : Set Point} (hr : r ≤ v) (hv : v ≤ T)
    (hs : ∀ ω, σ ω ≤ v) (h : Tail.Pred F H) (hz : ∀ ω t y, σ ω < t → H t ω y = 0)
    (hi : Tail.Jump b D H r v S N)
    (hB : ∀ᵐ ω ∂Bias.law P Z T, Tail.clock a.val r v H ω ≤ B)
    (hA : ∀ᵐ ω ∂Bias.law P Z T, Tail.clock a.val r (σ ω) (fun t ω y => R ω t y) ω ≤ A) :
    CompensatedTail (Bias.law P Z T) F a.val (biasTailConstant a) B A r v N := by
  have hc := qcamp_mass mc (withDensity_absolutelyContinuous _ _)
  apply hilbert_of_scalar mc.predictable mc.nonneg (scalar_Q_tail hc) b hr hv hs h hz hi hB
  filter_upwards [hA] with ω hω
  exact (amplitudeClock_eq a (fun t ω y => R ω t y) r (σ ω) ω).le.trans hω

theorem marked_compensated_tail
    (mc : StableMassChange D X Y T Z (Bias.law P Z T) R L K)
    (b : HilbertBasis ι ℝ E) : MarkedTailGoal D (Bias.law P Z T) R T b := by
  intro r v hr hv σ hσ _ hτ H h S _ N hi B A _ _ hB hA
  have hc := qcamp_mass mc (withDensity_absolutelyContinuous _ _)
  have hp : Tail.Pred F (stopVector σ H) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    exact Measurable.ite (measurable_fst (β := ℝ)
      (SheTheorem.predictable_stochasticInterval hσ)) h measurable_const
  have he (ω) : ↑(σ ω).untopA = σ ω := by
    have hne : σ ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (hτ ω)
    rw [WithTop.untopA_eq_untop hne,WithTop.coe_untop]
  refine hilbert_of_scalar mc.predictable mc.nonneg (scalar_Q_tail hc) b hr hv
    (σ := fun ω => (σ ω).untopA) ?_ hp ?_ hi hB hA
  · intro ω
    exact WithTop.coe_le_coe.mp ((he ω).le.trans (hτ ω))
  · intro ω t y ht
    have ht' : ¬ (↑t : WithTop ℝ≥0) ≤ σ ω := by
      rw [← he ω]
      exact (WithTop.coe_lt_coe.mpr ht).not_ge
    exact if_neg fun h => ht' h.2

theorem marked_path_compensated_tail
    {u w : Paths.Field Ω} {μ ν : FiniteMeasure ℝ} {U : Set ℝ} {ξ γ d : ℝ}
    {hξ : 0 < ξ} {hI : U.OrdConnected} {hBd : a.val < 2 → Bornology.IsBounded U}
    {hFull : a.val = 2 → U = univ}
    (hx : MarkedPath D (.regularized ξ hξ U hI hBd hFull) γ μ X u)
    (hy : MarkedPath D (.regularized ξ hξ U hI hBd hFull) γ ν Y w)
    (ho : ∀ᵐ ω ∂P, ∀ t, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d)
    (T : ℝ≥0) (b : HilbertBasis ι ℝ E) :
    MarkedTailGoal D (Bias.law P (ratio X Y d) T) (relative U ξ γ X Y u w) T b :=
  marked_compensated_tail (marked_mass_change hx hy ho hd he T) b

#check @original_marked_hilbert
#check @marked_compensated_tail
#check @marked_path_compensated_tail
#print axioms original_marked_hilbert
#print axioms marked_compensated_tail
#print axioms marked_path_compensated_tail
end DotBias6
