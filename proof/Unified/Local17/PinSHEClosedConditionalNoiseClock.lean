/- Isolated replay of 0fab9adc:unified-paper/lean-closed-lemmas-prework/SHEClosed/Conditional/NoiseClock.lean. -/
module

public import Unified.Local17.PinSHEClosedConditionalStopped
public import Mathlib.Analysis.InnerProductSpace.Basic

/-! Event-tested noise-clock for a given stochastic integral and its clock.
No construction of stochastic integrals is assumed globally. -/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
namespace G17Closed.Conditional
noncomputable section

variable {Ω : Type*} [m₀ : MeasurableSpace Ω]

/-- Deterministic increment window of a supplied Hilbert-valued integral. -/
def maximum {E : Type*} [NormedAddCommGroup E] (r t : ℝ) (M : ℝ → Ω → E) (ω : Ω) :=
  ⨆ s ∈ Icc r t, ‖M s ω - M r ω‖ₑ

def energy {E : Type*} [NormedAddCommGroup E] (α r t : ℝ)
    (H : ℝ → Ω → ℝ → E) (ω : Ω) :=
  ∫⁻ s in Ioc r t, ∫⁻ y, ‖H s ω y‖ₑ ^ α

abbrev Pair (Ω : Type*) := (Ω → ℝ≥0∞) × (Ω → ℝ≥0∞)

/-- Admissible outputs of the normalized Gaussian driver at a fixed horizon.
A family must be supplied independently of the desired moment bound. -/
def GaussianMax (P : Measure Ω) (D : Set (Pair Ω)) (q : ℝ) (C : ℝ≥0∞) : Prop :=
  ∀ d ∈ D, (∫⁻ ω, d.1 ω ^ q ∂P) ≤ C * ∫⁻ ω, d.2 ω ^ (q / 2) ∂P

/-- Locality on restricting the integrand to (r,t] and a past event. -/
def Maskable (P : Measure Ω) (events : Set (Set Ω)) (D : Set (Pair Ω)) (X A : Ω → ℝ≥0∞) : Prop :=
  ∀ G ∈ events, ∃ d ∈ D, d.1 =ᵐ[P] G.indicator X ∧ d.2 =ᵐ[P] G.indicator A

def StableTail (P : Measure Ω) (events : Set (Set Ω)) (α : ℝ) (C : ℝ≥0∞)
    (X A : Ω → ℝ≥0∞) : Prop :=
  ∀ G ∈ events, ∀ l : ℝ, 0 < l →
    P ({ω | ENNReal.ofReal l < X ω} ∩ G) ≤
      C * ∫⁻ ω in G, min 1 (A ω / ENNReal.ofReal (l ^ α)) ∂P

def MomentOn (P : Measure Ω) (events : Set (Set Ω)) (α q : ℝ) (C : ℝ≥0∞)
    (X A : Ω → ℝ≥0∞) : Prop :=
  ∀ G ∈ events, (∫⁻ ω in G, X ω ^ q ∂P) ≤ C * ∫⁻ ω in G, A ω ^ (q / α) ∂P

private theorem mask_power (P : Measure Ω) {G : Set Ω} (hG : MeasurableSet G)
    (X : Ω → ℝ≥0∞) {q : ℝ} (hq : 0 < q) :
    (∫⁻ ω, G.indicator X ω ^ q ∂P) = ∫⁻ ω in G, X ω ^ q ∂P := by
  rw [← lintegral_indicator hG]
  apply lintegral_congr
  intro ω
  by_cases h : ω ∈ G <;> simp [h, ENNReal.zero_rpow_of_pos hq]

theorem gaussian_on (P : Measure Ω) (events : Set (Set Ω))
    (hm : ∀ G ∈ events, MeasurableSet G) (D : Set (Pair Ω))
    {q : ℝ} (hq : 1 ≤ q) {C : ℝ≥0∞} (hmax : GaussianMax P D q C)
    {X A : Ω → ℝ≥0∞} (mask : Maskable P events D X A) :
    MomentOn P events 2 q C X A := by
  intro G hG
  obtain ⟨⟨Y, B⟩, hd, rfl', rfl''⟩ := mask G hG
  have he := hmax _ hd
  have hp : 0 < q := zero_lt_one.trans_le hq
  rw [← mask_power P (hm G hG) X hp, ← mask_power P (hm G hG) A (half_pos hp)]
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (he.trans_eq ?_)
  · filter_upwards [rfl'] with ω h using congrArg (fun z : ℝ≥0∞ => z ^ q) h.symm
  · apply congrArg (C * ·)
    apply lintegral_congr_ae
    filter_upwards [rfl''] with ω h using congrArg (fun z : ℝ≥0∞ => z ^ (q / 2)) h

theorem stable_on (P : Measure Ω) (events : Set (Set Ω))
    {X A : Ω → ℝ≥0∞} (hx : Measurable X) (ha : Measurable A)
    {α q : ℝ} (hq : 1 ≤ q) (hqa : q < α) {C : ℝ≥0∞} (hc : C ≠ ∞)
    (tail : StableTail P events α C X A) :
    MomentOn P events α q (C * ENNReal.ofReal (α / (α - q))) X A := by
  intro G hG
  apply clock_tail_moment (P.restrict G) hx ha (zero_lt_one.trans_le hq) hqa hc
  intro l hl
  rw [Measure.restrict_apply (measurableSet_lt measurable_const hx)]
  exact tail G hG l hl

theorem moment_univ {P : Measure Ω} {events : Set (Set Ω)} (hu : univ ∈ events)
    {α q : ℝ} {C : ℝ≥0∞} {X A : Ω → ℝ≥0∞} (h : MomentOn P events α q C X A) :
    (∫⁻ ω, X ω ^ q ∂P) ≤ C * ∫⁻ ω, A ω ^ (q / α) ∂P := by
  simpa using h univ hu

/-- The three alternatives for the missing stochastic estimates. The stable
case also handles deterministic mark restrictions at q = 1. The Gaussian
family D is shared by all events, and C is fixed before testing the events. -/
inductive WindowInputs (P : Measure Ω) (events : Set (Set Ω))
    (X A : Ω → ℝ≥0∞) : ℝ → ℝ → ℝ≥0∞ → Prop where
  | stable {α q : ℝ} {C : ℝ≥0∞} (ha : α < 2) (hq : 1 ≤ q) (hlt : q < α)
      (hc : C ≠ ∞) (tail : StableTail P events α C X A) :
      WindowInputs P events X A α q (C * ENNReal.ofReal (α / (α - q)))
  | gaussian {q : ℝ} {C : ℝ≥0∞} (hq : 1 ≤ q) (hc : C ≠ ∞)
      (D : Set (Pair Ω)) (hmax : GaussianMax P D q C) (mask : Maskable P events D X A) :
      WindowInputs P events X A 2 q C
  | finiteMarks (stop : ∀ G ∈ events, StoppedL2 (P.restrict G) X A) :
      WindowInputs P events X A 2 1 18

/-- Apply to every deterministic window and every admissible integrand with
the same constant. The two conclusions give the moment and its conditional
version tested on all past events, including for infinite expectations. -/
theorem noise_clock_window {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (past : MeasurableSpace Ω) (hm : past ≤ m₀)
    {α q r t : ℝ} (_hr : 0 ≤ r) (_ht : r ≤ t)
    (H : ℝ → Ω → ℝ → E) (M : ℝ → Ω → E)
    (_finite : ∀ᵐ ω ∂P, energy α r t H ω < ∞)
    (hx : @Measurable Ω _ m₀ _ (maximum r t M))
    (ha : @Measurable Ω _ m₀ _ (energy α r t H)) {K : ℝ≥0∞}
    (inputs : @WindowInputs Ω m₀ P {G | MeasurableSet[past] G}
      (maximum r t M) (energy α r t H) α q K) :
    K < ∞ ∧
    (∫⁻ ω, maximum r t M ω ^ q ∂P) ≤ K * ∫⁻ ω, energy α r t H ω ^ (q / α) ∂P ∧
    @MomentOn Ω m₀ P {G | MeasurableSet[past] G} α q K (maximum r t M) (energy α r t H) := by
  let events := {G | MeasurableSet[past] G}
  suffices K < ∞ ∧ @MomentOn Ω m₀ P events α q K (maximum r t M) (energy α r t H) from
    ⟨this.1, @moment_univ Ω m₀ P events MeasurableSet.univ _ _ _ _ _ this.2, this.2⟩
  generalize energy α r t H = A at *
  cases inputs with
  | stable _ hq hlt hc tail =>
    exact ⟨ENNReal.mul_lt_top hc.lt_top ENNReal.ofReal_lt_top,
      @stable_on Ω m₀ P events _ _ hx ha _ _ hq hlt _ hc tail⟩
  | gaussian hq hc D hmax mask =>
    exact ⟨hc.lt_top, @gaussian_on Ω m₀ P events (fun _ hg => hm _ hg) D _ hq _ hmax _ _ mask⟩
  | finiteMarks stop =>
    refine ⟨by norm_num, fun G hg => ?_⟩
    simpa only [ENNReal.rpow_one] using @stopped_first Ω m₀ (P.restrict G) _ _ hx ha (stop G hg)

end
end G17Closed.Conditional
