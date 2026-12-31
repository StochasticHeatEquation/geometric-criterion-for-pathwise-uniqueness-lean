import DotBias6.WPeak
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

theorem original_white_scalar [IsProbabilityMeasure Q]
    (hw : WalshMoment W Q T R) (p : PredictableField F H) (lH : LocallySquareIntegrable P H)
    (hr : r ≤ V) (hv : V ≤ T) (hs : ∀ ω, b ω ≤ V)
    (hz : ∀ ω s y, s ∉ Ioc r (b ω) → H s ω y = 0)
    {I : ℝ≥0 → Ω → ℝ}
    (hi : ∀ᵐ ω ∂Q, ∀ t ∈ Icc r V, I t ω = √2 * localIntegral W p lH t ω)
    (ha : 0 ≤ a) (hB : 0 ≤ B) {l : ℝ} (hl : 0 < l)
    (hA : ∀ᵐ ω ∂Q, Tail.clock 2 r (b ω) R ω ≤ ENNReal.ofReal a)
    (hb : ∀ᵐ ω ∂Q, Tail.clock 2 r V H ω ≤ ENNReal.ofReal B)
    (G : Set Ω) (hG : MeasurableSet[F r] G) :
    Q (G ∩ {ω | ∃ t ∈ Icc r V, l < |I t ω|}) ≤
      ENNReal.ofReal (32 * budget 2 l B a) * Q G := by
  let M := fun t ω => √2 * localIntegral W p lH t ω
  have had : Adapted F M := fun t =>
    measurable_const.mul (((localIntegral_spec W p lH).2.2.1 t).measurable)
  have hc (ω) : Continuous (fun t => M t ω) :=
    continuous_const.mul ((localIntegral_spec W p lH).1.1 ω)
  refine (measure_mono_ae ?_).trans (gaussian_peak hv had hc ha hB hl hG ?_)
  · filter_upwards [hi] with ω hω
    rintro ⟨hg,t,ht,hx⟩
    exact ⟨hg,t,ht,by simpa only [Real.norm_eq_abs,hω t ht,M] using hx⟩
  intro τ hτ ht
  have he : Tail.window r V H = H := by
    funext s ω y
    by_cases hh : s ∈ Ioc r V
    · simp [Tail.window,hh]
    have hk : s ∉ Ioc r (b ω) := fun h' => hh ⟨h'.1,h'.2.trans (hs ω)⟩
    simp [Tail.window,hh,hz _ _ _ hk]
  have h := hw p lH (hr.trans hv) hz ha hA hG hτ ht
  simp only [M,← ofReal_norm,Real.norm_eq_abs,← ENNReal.ofReal_pow (abs_nonneg _),sq_abs]
  refine h.trans ?_
  rw [mul_assoc,← setLIntegral_const]
  apply mul_le_mul_right
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_of_ae hb] with ω hω
  rw [Tail.clock_two] at hω
  exact ((Tail.scalar_energy H T ω).ge.trans (by
    have hx := Tail.energy_window_le r V H T ω
    rw [he] at hx
    exact hx.trans hω))

theorem white_path_compensated_tail    (hx : WhitePath W (.regularized ξ hξ A hI hB hFull) γ μ X u)
    (hy : WhitePath W (.regularized ξ hξ A hI hB hFull) γ ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d) (T : ℝ≥0)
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
  obtain ⟨hm,hp,h0,_⟩ := white_ratio hx hy ho hd he
  haveI : IsProbabilityMeasure Q := Bias.probability hm hp h0 T
  exact original_white_hilbert (Q := Q) (withDensity_absolutelyContinuous _ _)
    (white_terminal_moment hx hy ho hd he T) e hr hv h hf hz hi ha hB' hl hA hb G hG

#print axioms original_white_scalar
#print axioms white_path_compensated_tail
end DotBias6
