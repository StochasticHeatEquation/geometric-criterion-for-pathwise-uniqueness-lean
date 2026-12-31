import Unified.BiasedShift.Dyadic
import Unified.DotTakeover.WindowHolder05
import Unified.DotTakeover.WindowBackward05

noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual (amplitude amplitude_pred)

namespace Unified.BiasedShift
open Unified.Local16
open ClockRoot
open ShortInput05

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {F : Filtration ℝ≥0 mΩ} {u : Paths.Field Ω}
  {α γ D x : ℝ} {δ t : ℝ≥0}

def normalizedCost (α γ D x : ℝ) (c : Scheme α) (u : Paths.Field Ω) (b : ℝ) (t : ℝ≥0) (ω : Ω) :=
  ∫⁻ z, ENNReal.ofReal (b⁻¹)^α * cost α D x (amplitude c γ u) ω z ∂Clock.spaceTime t

def normalizedSquare (D x : ℝ) (u : Paths.Field Ω) (b : ℝ) (t : ℝ≥0) (ω : Ω) :=
  ∫⁻ z, (ENNReal.ofReal (b⁻¹) * (ENNReal.ofReal (w D x z) * read u ω z))^2 ∂Clock.spaceTime t

theorem holderCost_finite {α γ : ℝ} (h : Range α γ) :
    holderCost α (j α γ) ≠ ∞ := by
  apply ENNReal.rpow_ne_top_of_nonneg _ ENNReal.ofReal_ne_top
  exact (κ_pos h).le

theorem normalizedCost_holder (h : Range α γ)
    (hu : Paths.PredictableField F.predictable u)
    (c : Scheme α) (hD : 1+(δ:ℝ) ≤ D) (hD' : D ≤ 128)
    (x : ℝ) (ht : t ≤ δ) (ω : Ω) {b : ℝ} (hb : 1 ≤ b) :
    normalizedCost α γ D x c u b t ω ≤
      (δ : ℝ≥0∞)^(κ α γ) * holderCost α (j α γ) * normalizedSquare D x u b t ω ^ (j α γ/2) := by
  let n := ENNReal.ofReal b⁻¹
  have hn : n ≠ ∞ := ENNReal.ofReal_ne_top
  have hn1 : n ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (inv_le_one_of_one_le₀ hb)
  have hpow : n^α ≤ n^(j α γ) := ENNReal.rpow_le_rpow_of_exponent_ge hn1 (j_lt_a h).le
  have ha := a_pos h
  have hj := j_pos h
  have hjs : α*γ < 2 := (j_lt_a h).trans_le h.a2
  have hi := holder_strip h.a1.le (g_pos h) h.g2 hjs hu c hD hD' x ht ω
  unfold normalizedCost normalizedSquare
  change (∫⁻ z, n^α * cost α D x (amplitude c γ u) ω z ∂Clock.spaceTime t) ≤
    (δ : ℝ≥0∞)^(κ α γ) * holderCost α (j α γ) *
      (∫⁻ z, (n * (ENNReal.ofReal (w D x z)*read u ω z))^2 ∂Clock.spaceTime t) ^ (j α γ/2)
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg ha.le hn)]
  simp only [mul_pow]
  rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top hn),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ j α γ/2),
    ← ENNReal.rpow_two, ← ENNReal.rpow_mul, show (2:ℝ)*(j α γ/2) = j α γ by ring]
  refine (mul_le_mul hpow hi zero_le zero_le).trans_eq ?_
  unfold heatEnergy κ θ j
  simp only [mul_pow]
  ac_rfl

end Unified.BiasedShift
