import DotBias6.ThroughComp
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

theorem original_marked_hilbert_through
    {u w : Paths.Field Ω} {μ ν : FiniteMeasure ℝ} {U : Set ℝ} {ξ γ d : ℝ}
    {hξ : 0 < ξ} {hI : U.OrdConnected} {hBd : a.val < 2 → Bornology.IsBounded U}
    {hFull : a.val = 2 → U = univ}
    (hx : MarkedPath D (.regularized ξ hξ U hI hBd hFull) γ μ X u)
    (hy : MarkedPath D (.regularized ξ hξ U hI hBd hFull) γ ν Y w)
    (ho : ∀ᵐ ω ∂P, ∀ t ≤ T, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d)
    (b : HilbertBasis ι ℝ E) {H : ℝ≥0 → Ω → ℝ → E} {N : ℝ≥0 → Ω → E}
    {σ : Ω → ℝ≥0} {S : Set Point} (hr : r ≤ v) (hv : v ≤ T)
    (hs : ∀ ω, σ ω ≤ v) (h : Tail.Pred F H) (hz : ∀ ω t y, σ ω < t → H t ω y = 0)
    (hi : Tail.Jump b D H r v S N)
    (hB : ∀ᵐ ω ∂Bias.law P (ratio X Y d) T, Tail.clock a.val r v H ω ≤ B)
    (hA : ∀ᵐ ω ∂Bias.law P (ratio X Y d) T, Tail.clock a.val r (σ ω) (fun t ω y => relative U ξ γ X Y u w ω t y) ω ≤ A) :
    CompensatedTail (Bias.law P (ratio X Y d) T) F a.val (biasTailConstant a) B A r v N := by
  have hc := qcamp_through hx hy ho hd he
  have ha := hI.measurableSet
  have pp := relative_pred_l28 ha (L28Jump.of_marked ha hx) (L28Jump.of_marked ha hy)
  apply hilbert_of_scalar pp relative_nonneg (scalar_Q_tail hc) b hr hv hs h hz hi hB
  filter_upwards [hA] with ω hω
  exact (amplitudeClock_eq a (fun t ω y => relative U ξ γ X Y u w ω t y) r (σ ω) ω).le.trans hω

theorem original_marked_scalar_through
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
    (hB : ∀ᵐ ω ∂Bias.law P (ratio X Y d) T, Tail.clock a.val r v H ω ≤ B)
    (hA : ∀ᵐ ω ∂Bias.law P (ratio X Y d) T, Tail.clock a.val r (σ ω) (fun t ω y => relative U ξ γ X Y u w ω t y) ω ≤ A) :
    CompensatedTail (Bias.law P (ratio X Y d) T) F a.val (biasTailConstant a) B A r v I := by
  intro l hl G hG
  have hc := qcamp_through hx hy ho hd he
  have ha := hI.measurableSet
  have pp := relative_pred_l28 ha (L28Jump.of_marked ha hx) (L28Jump.of_marked ha hy)
  have h0 (z : Ω × Point) (ht : z.2.1 ∉ Ioc r (σ z.1)) : g z = 0 := by
    simpa [hz _ _ _ ht] using hu z
  have hh := scalar_Q_tail hc hi hr hv (fun z ht => h0 z fun hp => ht.not_gt hp.1) hl hG
  refine (measure_mono ?_).trans (hh.trans ?_)
  · rintro ω ⟨hw,t,ht,h'⟩
    exact ⟨hw,t,ht.2,h'⟩
  rw [← tail_scaling a.property.1,biasTailConstant,mul_assoc,mul_assoc]
  refine mul_le_mul' (by norm_num : (400:ℝ≥0∞) ≤ 25600) ?_
  rw [← mul_assoc,← setLIntegral_const]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_of_ae hB,ae_restrict_of_ae hA] with ω hw ha
  have he := (amplitudeClock_eq a (fun t ω y => relative U ξ γ X Y u w ω t y) r (σ ω) ω).le.trans ha
  exact (fee_clock h pp relative_nonneg ω ((clock_slice a ω _ (hs ω)).trans hw)
    he (fun p => h0 (ω,p)) (fun p => hu (ω,p)) hl).trans (mul_le_mul_left (le_max_right ..) _)

theorem marked_tail_exists_through
    {u w : Paths.Field Ω} {μ ν : FiniteMeasure ℝ} {U : Set ℝ} {ξ γ d : ℝ}
    {hξ : 0 < ξ} {hI : U.OrdConnected} {hBd : a.val < 2 → Bornology.IsBounded U}
    {hFull : a.val = 2 → U = univ}
    (hx : MarkedPath D (.regularized ξ hξ U hI hBd hFull) γ μ X u)
    (hy : MarkedPath D (.regularized ξ hξ U hI hBd hFull) γ ν Y w)
    (ho : ∀ᵐ ω ∂P, ∀ t ≤ T, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d)
    (b : HilbertBasis ι ℝ E)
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
  rw [tailFactor_stable]
  exact (original_marked_hilbert_through hx hy ho hd he b hr hv ht hp hz hi hc ha).real
    (biasTailConstant_finite a).ne a.property.1 hB hA hl G hG

#print axioms original_marked_hilbert_through
#print axioms original_marked_scalar_through
#print axioms marked_tail_exists_through
end DotBias6
