import DotBias6.ThroughMoment
import DotBias6.ThroughMarked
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

theorem white_scalar_real
    (hx : WhitePath W (.regularized ξ hξ A hI hB hFull) γ μ X u)
    (hy : WhitePath W (.regularized ξ hξ A hI hB hFull) γ ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r ≤ T, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d)
    (p : PredictableField F H) (lH : LocallySquareIntegrable P H)
    (hr : r ≤ V) (hv : V ≤ T) (hs : ∀ ω, b ω ≤ V)
    (hz : ∀ ω s y, s ∉ Ioc r (b ω) → H s ω y = 0)
    {I : ℝ≥0 → Ω → ℝ}
    (hi : ∀ᵐ ω ∂P, ∀ t ∈ Icc r V, I t ω = √2 * localIntegral W p lH t ω)
    (hB' : 0 ≤ B) (ha : 0 ≤ a) {l : ℝ} (hl : 0 < l)
    (hb : ∀ᵐ ω ∂Bias.law P (ratio X Y d) T, Tail.clock 2 r V H ω ≤ ENNReal.ofReal B)
    (hA : ∀ᵐ ω ∂Bias.law P (ratio X Y d) T,
      Tail.clock 2 r (b ω) (whiteRelative A ξ γ X Y u v) ω ≤ ENNReal.ofReal a)
    (G : Set Ω) (hG : MeasurableSet[F r] G) :
    let Q := Bias.law P (ratio X Y d) T
    Q (G ∩ {ω | ∃ t ∈ Icc r V, l < |I t ω|}) ≤
      ENNReal.ofReal (tailFactor 2 * budget 2 l B a) * Q G := by
  intro Q
  haveI : IsProbabilityMeasure Q := white_probability_through hx hy ho hd he
  have hac : Q ≪ P := withDensity_absolutelyContinuous _ _
  rw [tailFactor_white]
  exact original_white_scalar (Q := Q) (white_terminal_moment_through hx hy ho hd he)
    p lH hr hv hs hz (hac.ae_le hi) ha hB' hl hA hb G hG

theorem white_hilbert_real
    (hx : WhitePath W (.regularized ξ hξ A hI hB hFull) γ μ X u)
    (hy : WhitePath W (.regularized ξ hξ A hI hB hFull) γ ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r ≤ T, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d)
    (e : HilbertBasis κ ℝ E)
    (hr : r ≤ V) (hv : V ≤ T) (h : Tail.Pred F K)
    (hz : ∀ ω s y, s ∉ Ioc r (b ω) → K s ω y = 0)
    (hi : ∃ (p : Tail.Pred F K) (hf : ∀ᵐ ω ∂P, Tail.clock 2 r V K ω ≠ ∞), Tail.Walsh W e p hf N)
    (hB' : 0 ≤ B) (ha : 0 ≤ a) {l : ℝ} (hl : 0 < l)
    (hb : ∀ᵐ ω ∂Bias.law P (ratio X Y d) T, Tail.clock 2 r V K ω ≤ ENNReal.ofReal B)
    (hA : ∀ᵐ ω ∂Bias.law P (ratio X Y d) T,
      Tail.clock 2 r (b ω) (whiteRelative A ξ γ X Y u v) ω ≤ ENNReal.ofReal a)
    (G : Set Ω) (hG : MeasurableSet[F r] G) :
    let Q := Bias.law P (ratio X Y d) T
    Q (G ∩ {ω | ∃ t ∈ Icc r V, l < ‖N t ω‖}) ≤
      ENNReal.ofReal (tailFactor 2 * budget 2 l B a) * Q G := by
  intro Q
  obtain ⟨_,hf,hI'⟩ := hi
  rw [tailFactor_white]
  exact white_path_compensated_tail_through hx hy ho hd he e hr hv h hf
    (fun ω t y ht => hz ω t y fun ha => ht.not_ge ha.2) hI' ha hB' hl hA hb G hG

#print axioms white_hilbert_real
#print axioms white_scalar_real
end DotBias6

open MeasureTheory ProbabilityTheory Set Filter Topology
open Unified Unified.Stable Unified.Stable.Laplace Unified.Local16 Unified.Tail Unified.BridgeScale
open scoped NNReal ENNReal RealInnerProductSpace Classical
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

theorem marked_scalar_real
    {u w : Paths.Field Ω} {μ ν : FiniteMeasure ℝ} {U : Set ℝ} {ξ γ d : ℝ}
    {hξ : 0 < ξ} {hI : U.OrdConnected} {hBd : a.val < 2 → Bornology.IsBounded U}
    {hFull : a.val = 2 → U = univ}
    (hx : MarkedPath D (.regularized ξ hξ U hI hBd hFull) γ μ X u)
    (hy : MarkedPath D (.regularized ξ hξ U hI hBd hFull) γ ν Y w)
    (ho : ∀ᵐ ω ∂P, ∀ t ≤ T, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d)
    {H : ℝ≥0 → Ω → ℝ → ℝ} {σ : Ω → ℝ≥0}
    (hr : r ≤ v) (hv : v ≤ T) (hs : ∀ ω, σ ω ≤ v) (h : Tail.Pred F H)
    (hz : ∀ ω t y, t ∉ Ioc r (σ ω) → H t ω y = 0)
    (hu : ∀ z, |g z| ≤ ‖H z.2.1 z.1 z.2.2.1‖ * max z.2.2.2 0)
    (hi : Compensated D g I)
    {B A : ℝ} (hb : 0 ≤ B) (ha : 0 ≤ A) {l : ℝ} (hl : 0 < l)
    (hB : ∀ᵐ ω ∂Bias.law P (ratio X Y d) T, Tail.clock a.val r v H ω ≤ ENNReal.ofReal B)
    (hA : ∀ᵐ ω ∂Bias.law P (ratio X Y d) T,
      Tail.clock a.val r (σ ω) (fun t ω y => relative U ξ γ X Y u w ω t y) ω ≤ ENNReal.ofReal A)
    (G : Set Ω) (hG : MeasurableSet[F r] G) :
    let Q := Bias.law P (ratio X Y d) T
    Q (G ∩ {ω | ∃ t ∈ Icc r v, l < |I t ω|}) ≤
      ENNReal.ofReal (tailFactor a.val * budget a.val l B A) * Q G := by
  intro Q
  rw [tailFactor_stable]
  simpa only [Real.norm_eq_abs] using (original_marked_scalar_through hx hy ho hd he hr hv hs h hz hu hi hB hA).real
    (biasTailConstant_finite a).ne a.property.1 hb ha hl G hG

theorem marked_hilbert_real
    {u w : Paths.Field Ω} {μ ν : FiniteMeasure ℝ} {U : Set ℝ} {ξ γ d : ℝ}
    {hξ : 0 < ξ} {hI : U.OrdConnected} {hBd : a.val < 2 → Bornology.IsBounded U}
    {hFull : a.val = 2 → U = univ}
    (hx : MarkedPath D (.regularized ξ hξ U hI hBd hFull) γ μ X u)
    (hy : MarkedPath D (.regularized ξ hξ U hI hBd hFull) γ ν Y w)
    (ho : ∀ᵐ ω ∂P, ∀ t ≤ T, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d)
    (b : HilbertBasis ι ℝ E) {H : ℝ≥0 → Ω → ℝ → E} {N : ℝ≥0 → Ω → E}
    {σ : Ω → ℝ≥0}  (hr : r ≤ v) (hv : v ≤ T)
    (hs : ∀ ω, σ ω ≤ v) (h : Tail.Pred F H) (hz : ∀ ω t y, t ∉ Ioc r (σ ω) → H t ω y = 0)
    (hi : Tail.Jump b D H r v univ N)
    {B A : ℝ} (hb : 0 ≤ B) (ha : 0 ≤ A) {l : ℝ} (hl : 0 < l)
    (hB : ∀ᵐ ω ∂Bias.law P (ratio X Y d) T, Tail.clock a.val r v H ω ≤ ENNReal.ofReal B)
    (hA : ∀ᵐ ω ∂Bias.law P (ratio X Y d) T,
      Tail.clock a.val r (σ ω) (fun t ω y => relative U ξ γ X Y u w ω t y) ω ≤ ENNReal.ofReal A)
    (G : Set Ω) (hG : MeasurableSet[F r] G) :
    let Q := Bias.law P (ratio X Y d) T
    Q (G ∩ {ω | ∃ t ∈ Icc r v, l < ‖N t ω‖}) ≤
      ENNReal.ofReal (tailFactor a.val * budget a.val l B A) * Q G := by
  intro Q
  rw [tailFactor_stable]
  exact (original_marked_hilbert_through hx hy ho hd he b hr hv hs h
    (fun ω t y ht => hz ω t y fun ha => ht.not_ge ha.2) hi hB hA).real
    (biasTailConstant_finite a).ne a.property.1 hb ha hl G hG

#print axioms marked_scalar_real
#print axioms marked_hilbert_real
end DotBias6
