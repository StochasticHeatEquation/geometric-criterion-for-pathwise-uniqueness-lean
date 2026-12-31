import DotBias6.ThroughProbe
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

theorem white_shifted_square_through    (hx : WhitePath W (.regularized ξ hξ A hI hB hFull) γ μ X u)
    (hy : WhitePath W (.regularized ξ hξ A hI hB hFull) γ ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r ≤ T, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d)
    (p : PredictableField F H) (l : LocallySquareIntegrable P H)
    (hr : r ≤ T) (hz : ∀ s ≤ r, ∀ ω y, H s ω y = 0) (hG : MeasurableSet[F r] G)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0))) (ht : ∀ ω, τ ω ≤ T) :
    let Q := Bias.law P (pinAt (ratio X Y d) T) T
    let J := whiteShiftField (whiteRelative A ξ γ X Y u v)
    (∫⁻ ω in G, ENNReal.ofReal ((shiftedScalar W p l J (τ ω) ω)^2) ∂Q)
      ≤ 8 * ∫⁻ ω in G, pathEnergy H T ω ∂Q := by
  intro Q J
  have hac : Q ≪ P := withDensity_absolutelyContinuous _ _
  have hQ : IsProbabilityMeasure Q := by
    obtain ⟨hm,hp,h0,_⟩ := white_ratio_through hx hy ho hd he
    exact Bias.probability hm hp h0 T
  let U := whiteStage (pinAt (ratio X Y d) T) J T
  let ρ := fun n => min (min (U n) (energyStop H n)) (fun ω => (τ ω : WithTop ℝ≥0))
  obtain ⟨hs,_,_,hc⟩ := white_stages_through hx hy ho hd he
  have hu (n) : IsStoppingTime F (ρ n) :=
    ((hs n).min (p.isStoppingTime_energyStop n)).min hτ
  have hn (n) : ρ n ≤ energyStop H n :=
    fun ω => (min_le_left (min (U n ω) (energyStop H n ω)) _).trans (min_le_right ..)
  refine stopped_probe_bound hac p l hr hz hG ρ hn ?_ ?_
  · intro n a
    have hh : ρ n ≤ U n := fun ω => (min_le_left (min (U n ω) (energyStop H n ω)) _).trans (min_le_left ..)
    exact white_scalar_probe_through hx hy ho hd he (k := (n:ℝ)+2)
      (by linarith [Nat.cast_nonneg (α:=ℝ) n]) (hu n) (fun ω => (hh ω).trans (min_le_left ..))
      n (fun ω => (hh ω).trans (min_le_right ..)) p l (hn n) a
  · filter_upwards [hc,hac.ae_le (l.isLocalizingSequence p).tendsto_top] with ω hw hg
    filter_upwards [hw,hg.eventually (lt_mem_nhds (WithTop.coe_lt_top T))] with n he' hg'
    apply WithTop.coe_injective
    rw [cap_coe]
    change min (↑T) (min (min (U n ω) (energyStop H n ω)) (↑(τ ω))) = ↑(τ ω)
    rw [show U n ω = ↑T from he',min_eq_left hg'.le,
      min_eq_right (WithTop.coe_le_coe.mpr (ht ω)),min_eq_right (WithTop.coe_le_coe.mpr (ht ω))]

theorem white_terminal_moment_through    (hx : WhitePath W (.regularized ξ hξ A hI hB hFull) γ μ X u)
    (hy : WhitePath W (.regularized ξ hξ A hI hB hFull) γ ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r ≤ T, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d)  :
    WalshMoment W (Bias.law P (ratio X Y d) T) T (whiteRelative A ξ γ X Y u v) := by
  rw [← pinAt_law P (ratio X Y d) T]
  apply walsh_moment (R := whiteRelative A ξ γ X Y u v) W (withDensity_absolutelyContinuous _ _) (white_relative_pred hI.measurableSet hx hy)
  intro H p l r hr hz G hG τ hτ ht
  exact white_shifted_square_through hx hy ho hd he p l hr hz hG hτ ht

theorem white_probability_through
    (hx : WhitePath W (.regularized ξ hξ A hI hB hFull) γ μ X u)
    (hy : WhitePath W (.regularized ξ hξ A hI hB hFull) γ ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r ≤ T, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d)
    : IsProbabilityMeasure (Bias.law P (ratio X Y d) T) := by
  obtain ⟨hm,hp,h0,_⟩ := white_ratio_through hx hy ho hd he
  rw [← pinAt_law P (ratio X Y d) T]
  exact Bias.probability hm hp h0 T

theorem white_path_compensated_tail_through    (hx : WhitePath W (.regularized ξ hξ A hI hB hFull) γ μ X u)
    (hy : WhitePath W (.regularized ξ hξ A hI hB hFull) γ ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r ≤ T, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d)
    (e : HilbertBasis κ ℝ E)
    (hr : r ≤ V) (hv : V ≤ T) (h : Tail.Pred F K)
    (hf : ∀ᵐ ω ∂P, Tail.clock 2 r V K ω ≠ ∞)
    (hz : ∀ ω s y, b ω < s → K s ω y = 0)
    (hi : Tail.Walsh W e h hf N)
    (ha : 0 ≤ a) (hB' : 0 ≤ B) {l : ℝ} (hl : 0 < l)
    (hA : ∀ᵐ ω ∂Bias.law P (ratio X Y d) T,
      Tail.clock 2 r (b ω) (whiteRelative A ξ γ X Y u v) ω ≤ ENNReal.ofReal a)
    (hb : ∀ᵐ ω ∂Bias.law P (ratio X Y d) T, Tail.clock 2 r V K ω ≤ ENNReal.ofReal B)
    (G : Set Ω) (hG : MeasurableSet[F r] G) :
    let Q := Bias.law P (ratio X Y d) T
    Q (G ∩ {ω | ∃ t ∈ Icc r V, l < ‖N t ω‖}) ≤
      ENNReal.ofReal (32 * budget 2 l B a) * Q G := by
  intro Q
  haveI : IsProbabilityMeasure Q := white_probability_through hx hy ho hd he
  exact original_white_hilbert (Q := Q) (withDensity_absolutelyContinuous _ _)
    (white_terminal_moment_through hx hy ho hd he) e hr hv h hf hz hi ha hB' hl hA hb G hG

theorem white_tail_exists_through
    (hx : WhitePath W (.regularized ξ hξ A hI hB hFull) γ μ X u)
    (hy : WhitePath W (.regularized ξ hξ A hI hB hFull) γ ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r ≤ T, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d)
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
  exact white_path_compensated_tail_through hx hy ho hd he e hr hv hp (Eventually.of_forall hf)
    hz hi ha hB' hl hA hc G hG

#print axioms white_terminal_moment_through
#print axioms white_path_compensated_tail_through
#print axioms white_tail_exists_through
end DotBias6
