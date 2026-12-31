import DotBias6.WCoord
import DotBias6.WBudget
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

theorem gaussian_peak [IsProbabilityMeasure Q]
    (hv : V ≤ T) (had : Adapted F N) (hc : ∀ ω, Continuous (fun t => N t ω))
    (ha : 0 ≤ a) (hB : 0 ≤ B) {l : ℝ} (hl : 0 < l)
    (hG : MeasurableSet[F r] G)
    (hb : ∀ {τ : Ω → ℝ≥0}, IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)) →
      (∀ ω, τ ω ≤ T) → (∫⁻ ω in G, ‖N (τ ω) ω‖ₑ^2 ∂Q) ≤
      (32 + 8 * ENNReal.ofReal a) * ENNReal.ofReal B * Q G) :
    Q (G ∩ {ω | ∃ t ∈ Icc r V, l < ‖N t ω‖}) ≤
      ENNReal.ofReal (32 * budget 2 l B a) * Q G := by
  let X := Tail.size N
  let d := ENNReal.ofReal l
  let j := Tail.hit X V d
  have hm : Adapted F X := by
    intro t
    let : MeasurableSpace Ω := F t
    exact (had t).eNorm
  have hx (ω) : Continuous (fun t => X t ω) := (hc ω).eNorm
  have hs := Tail.hit_stop hm (Tail.detect_cont hx) V d
  have ht (ω) : j ω ≤ T := (Tail.hit_le X V d ω).trans hv
  have hu : Measurable (fun ω => ‖N (j ω) ω‖ₑ^2) := (at_stop_meas had hc hs ht).eNorm.pow_const _
  have hd : d ≠ 0 := (ENNReal.ofReal_pos.mpr hl).ne'
  have hd' : d ≠ ∞ := ENNReal.ofReal_ne_top
  apply gauss_budget ha hB hl (measure_ne_top _ _) (measure_mono inter_subset_left)
  have he := meas_ge_le_lintegral_div (μ := Q.restrict G) hu.aemeasurable
    (pow_ne_zero 2 hd) (ENNReal.pow_ne_top hd')
  rw [Measure.restrict_apply (measurableSet_le measurable_const hu),inter_comm] at he
  have hz : Q (G ∩ {ω | ∃ t ∈ Icc r V, l < ‖N t ω‖}) ≤
      (∫⁻ ω in G, ‖N (j ω) ω‖ₑ^2 ∂Q) / d^2 := by
    refine le_trans (measure_mono ?_) he
    rintro ω ⟨hω,t,ht',h⟩
    have hy : d < Tail.peak X V ω := by
      simp only [Tail.peak,lt_iSup_iff]
      exact ⟨t,ht'.2,by rw [show X t ω = ‖N t ω‖ₑ from rfl,← ofReal_norm]
                        exact (ENNReal.ofReal_lt_ofReal_iff (hl.trans h)).mpr h⟩
    exact ⟨hω,pow_le_pow_left₀ zero_le (Tail.le_hit_val (hx ω) hy) _⟩
  rw [ENNReal.le_div_iff_mul_le (.inl (pow_ne_zero 2 hd))
    (.inl (ENNReal.pow_ne_top hd')),mul_comm] at hz
  exact hz.trans (hb hs ht)

theorem original_white_hilbert [IsProbabilityMeasure Q] (hac : Q ≪ P)
    (hw : WalshMoment W Q T R) (e : HilbertBasis κ ℝ E)
    (hr : r ≤ V) (hv : V ≤ T) (h : Tail.Pred F K)
    (hf : ∀ᵐ ω ∂P, Tail.clock 2 r V K ω ≠ ∞)
    (hz : ∀ ω s y, b ω < s → K s ω y = 0)
    (hi : Tail.Walsh W e h hf N)
    (ha : 0 ≤ a) (hB : 0 ≤ B) {l : ℝ} (hl : 0 < l)
    (hA : ∀ᵐ ω ∂Q, Tail.clock 2 r (b ω) R ω ≤ ENNReal.ofReal a)
    (hb : ∀ᵐ ω ∂Q, Tail.clock 2 r V K ω ≤ ENNReal.ofReal B)
    (G : Set Ω) (hG : MeasurableSet[F r] G) :
    Q (G ∩ {ω | ∃ t ∈ Icc r V, l < ‖N t ω‖}) ≤
      ENNReal.ofReal (32 * budget 2 l B a) * Q G :=
  gaussian_peak hv hi.1 hi.2.1 ha hB hl hG
    (fun {_} hτ ht => at_stop_hilbert hac hw e hr hv h hf hz hi ha hA hb hG hτ ht)

#print axioms gaussian_peak
#print axioms original_white_hilbert
end DotBias6
