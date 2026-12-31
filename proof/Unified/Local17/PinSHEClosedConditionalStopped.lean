/- Isolated replay of 0fab9adc:unified-paper/lean-closed-lemmas-prework/SHEClosed/Conditional/Stopped.lean. -/
module

public import Unified.Local17.PinSHEClosedConditionalTail
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
namespace G17Closed.Conditional
variable {Ω : Type*} [m₀ : MeasurableSpace Ω]

/-- Gaussian finite-mark approximation. Y is the stopped maximum, Z the terminal norm. -/
def StoppedL2 (μ : Measure Ω) (X A : Ω → ℝ≥0∞) : Prop :=
  ∀ l : ℝ, 0 < l → ∃ Y Z : Ω → ℝ≥0∞, Measurable Y ∧
    (∀ᵐ ω ∂μ, A ω < ENNReal.ofReal (l ^ 2) → X ω = Y ω) ∧
    (∫⁻ ω, Y ω ^ 2 ∂μ) ≤ 4 * ∫⁻ ω, Z ω ^ 2 ∂μ ∧
    (∫⁻ ω, Z ω ^ 2 ∂μ) = 2 * ∫⁻ ω, min (A ω) (ENNReal.ofReal (l ^ 2)) ∂μ

theorem stopped_first (μ : Measure Ω) {X A : Ω → ℝ≥0∞}
    (hX : Measurable X) (hA : Measurable A) (stop : StoppedL2 μ X A) :
    (∫⁻ ω, X ω ∂μ) ≤ 18 * ∫⁻ ω, A ω ^ (1 / 2 : ℝ) ∂μ := by
  apply approx_tail_moment μ hX hA
  intro l hl
  obtain ⟨Y, Z, hY, heq, hd, hi⟩ := stop l hl
  rw [hi] at hd
  let z := ENNReal.ofReal (l ^ 2)
  have hz : z ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hf : z ≠ ∞ := ENNReal.ofReal_ne_top
  let B := ∫⁻ ω, min (A ω) z ∂μ
  calc
    _ ≤ μ ({ω | z ≤ Y ω ^ 2} ∪ {ω | z ≤ min (A ω) z}) := by
      apply measure_mono_ae
      filter_upwards [heq] with ω hω
      intro hw
      rcases lt_or_ge (A ω) z with h | h
      · left
        change z ≤ Y ω ^ 2
        unfold z
        rw [ENNReal.ofReal_pow hl.le, ← hω h]
        exact pow_le_pow_left (le_of_lt hw) 2
      · exact Or.inr (le_min h le_rfl)
    _ ≤ _ := (measure_union_le _ _).trans <| calc
      _ ≤ (∫⁻ ω, Y ω ^ 2 ∂μ) / z + B / z :=
        add_le_add (meas_ge_le_lintegral_div (hY.pow_const (2 : ℕ)).aemeasurable hz hf)
          (meas_ge_le_lintegral_div (hA.min measurable_const).aemeasurable hz hf)
      _ ≤ 4 * (2 * B) / z + B / z := add_le_add_left (ENNReal.div_le_div_right hd z) _
      _ = 9 * z⁻¹ * B := by simp only [div_eq_mul_inv]; ring

def StoppedOn (μ : Measure Ω) (m : MeasurableSpace Ω) (X A : Ω → ℝ≥0∞) : Prop :=
  ∀ G : Set Ω, MeasurableSet[m] G → @StoppedL2 Ω m₀ (μ.restrict G) X A

theorem stopped_first_on (μ : Measure Ω) (m : MeasurableSpace Ω)
    {X A : Ω → ℝ≥0∞} (hX : @Measurable Ω _ m₀ _ X) (hA : @Measurable Ω _ m₀ _ A)
    (stop : @StoppedOn Ω m₀ μ m X A) :
    ∀ G : Set Ω, MeasurableSet[m] G → (∫⁻ ω in G, X ω ∂μ) ≤
      18 * ∫⁻ ω in G, A ω ^ (1 / 2 : ℝ) ∂μ :=
  fun G hG => @stopped_first Ω m₀ _ _ _ hX hA (stop G hG)

end G17Closed.Conditional
