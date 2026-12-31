/- Isolated replay of 0fab9adc:unified-paper/lean-closed-lemmas-prework/Actual/Noise.lean. -/
import Unified.Local17.PinWeightedCompose
import Unified.ConvMild
import Unified.TailInterface

open MeasureTheory Set Filter SheTheorem Unified G17Closed.Joint G17Closed.Conditional G17Closed.Weighted
open scoped ENNReal NNReal Topology
noncomputable section
namespace G17Closed.Actual
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
  {u : Paths.Field Ω} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {γ q : ℝ}
  {W : WhiteNoise P F} {α : Stable.Index} {D : Stable.MarkedPRM α P F}

theorem gaussian_mass (h : Gaussian.Solution W γ μ X u) : LMass P (field u) (2*γ) := by
  intro r hr
  filter_upwards [h.global_clock] with ω hw
  have h' := (hw r.toNNReal).ne
  unfold Clock.spaceTime at h'
  rw [Real.coe_toNNReal _ hr.le] at h'
  exact h'

theorem stable_mass (h : Stable.LocalSolution D γ μ X u) : LMass P (field u) (α.val*γ) := by
  intro r hr
  filter_upwards [h.global_clock] with ω hw
  have h' := (hw r.toNNReal).ne
  unfold Clock.spaceTime at h'
  rw [Real.coe_toNNReal _ hr.le] at h'
  exact h'

def whiteC (q : ℝ) := ENNReal.ofReal (Tail.gaussConst q)
def jumpC (α : Stable.Index) (q : ℝ) :=
  Stable.finiteConstant α * ENNReal.ofReal (α.val / (α.val-q))

theorem whiteC_ne (q : ℝ) : whiteC q ≠ ∞ := ENNReal.ofReal_ne_top
theorem jumpC_ne (α : Stable.Index) (q : ℝ) : jumpC α q ≠ ∞ :=
  ENNReal.mul_ne_top (Stable.finiteConstant_lt_top α).ne ENNReal.ofReal_ne_top

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [Countable ι] {b : HilbertBasis ι ℝ E} {T r : ℝ≥0} {M : ℝ≥0 → Ω → E}
  {H : ℝ≥0 → Ω → ℝ → E} {hH : Tail.Pred F H} {hf : ∀ᵐ ω ∂P, Tail.clock 2 r T H ω ≠ ∞}

theorem white_windows (j : Tail.Walsh W b hH hf M) (hq : 1 ≤ q) :
    WindowInputs P {G | MeasurableSet[F r] G}
      (Tail.maximum r T M) (Tail.clock 2 r T H) 2 q (whiteC q) := by
  let family := {d : G17Closed.Conditional.Pair Ω | ∃ G : Set Ω, MeasurableSet[F r] G ∧
    d = (G.indicator (Tail.maximum r T M), G.indicator (Tail.clock 2 r T H))}
  refine .gaussian hq (whiteC_ne q) family ?_ ?_
  · rintro _ ⟨G,hG,rfl⟩
    have hg : MeasurableSet G := F.le _ _ hG
    have aux (f : Ω → ℝ≥0∞) {p : ℝ} (hp : 0 < p) :
        (∫⁻ ω, G.indicator f ω ^ p ∂P) = ∫⁻ ω in G, f ω ^ p ∂P := by
      rw [← lintegral_indicator hg]
      exact lintegral_congr fun ω => by by_cases hw : ω ∈ G <;> simp [hw,ENNReal.zero_rpow_of_pos hp]
    have hq' := zero_lt_one.trans_le hq
    simpa only [aux _ hq',aux _ (half_pos hq'),whiteC] using j.gaussian_maximal_clock hG hq
  · intro G hG
    exact ⟨_, ⟨G,hG,rfl⟩, Filter.EventuallyEq.rfl, Filter.EventuallyEq.rfl⟩

theorem jump_windows {S : Set Stable.Point} (j : Tail.Jump b D H r T S M)
    (hp : Tail.Pred F H) (hs : MeasurableSet S) (hq : 1 ≤ q) (hlt : q < α.val) :
    WindowInputs P {G | MeasurableSet[F r] G}
      (Tail.maximum r T M) (Tail.clock α.val r T H) α.val q (jumpC α q) := by
  refine .stable α.property.2 hq hlt (Stable.finiteConstant_lt_top α).ne ?_
  intro G hG l hl
  rw [inter_comm]
  exact j.stable_clock_tail hp hs hG hl

omit m [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem maximum_eq (M : ℝ≥0 → Ω → E) (T : ℝ≥0) :
    maximum 0 T (fun s ω => M s.toNNReal ω) = Tail.maximum 0 T M := by
  rfl

end G17Closed.Actual
