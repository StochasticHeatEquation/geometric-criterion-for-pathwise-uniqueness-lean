import Unified.Theory10.Heat

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory10
open Unified.Stable Unified.Tail
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {M R : ℝ} (hm : 0 < M)
open SheTheorem Unified.Conv Unified.Couple.Lip
open scoped Unified.Conv
variable {u v c : ℝ≥0 → Ω → ℝ → ℝ} {τ : Ω → WithTop ℝ≥0}

theorem zero_box (U : Set ℝ) : box 0 U = 0 := by simp [box]

omit [IsProbabilityMeasure P] in
theorem power_zero (hu : PredictableField F u) {ω : Ω}
    (h : power S univ u ω = 0) : ∀ᵐ p ∂box S univ, vecTest u ω p = 0 := by
  have hm : Measurable (vecTest u ω) := (vec_meas (H := u) hu).comp measurable_prodMk_left
  have he := (lintegral_eq_zero_iff (hm.eNorm.pow_const (2 : ℕ))).mp h
  filter_upwards [he] with p hp
  simpa using hp

variable {L : ℝ} (A : Heat) (hc : Multiplier F U c L)
include hu hc in
omit [IsProbabilityMeasure P] in
theorem short_power (hu' : PredictableField F u) {r d : ℝ≥0}
    (hS : S ≤ T) (hd : S ≤ r + d) (h : (∫⁻ ω, power r univ u ω ∂P) = 0) :
    (∫⁻ ω, power S U (drive A S c u) ω ∂P) ≤
      ENNReal.ofReal (L ^ 2 * heatNorm T * heatNorm d) * ∫⁻ ω, power S univ u ω ∂P := by
  have he := (lintegral_eq_zero_iff (power_meas (H := u) hu' r univ)).mp h
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [he] with ω hw
  exact drive_bound hu A hc hS hd (power_zero hu' hw)

include hu hc in
theorem drive_fin (hu' : PredictableField F u) {n : ℝ≥0∞} (hn : n ≠ ∞)
    (hx : ∀ ω, power S univ u ω ≤ n) :
    (∫⁻ ω, power S U (drive A S c u) ω ∂P) ≠ ∞ := by
  have hi : (∫⁻ ω, power S univ u ω ∂P) ≠ ∞ :=
    ne_top_of_le_ne_top (by simpa using hn : (∫⁻ _ : Ω, n ∂P) ≠ ∞) (lintegral_mono hx)
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hi)
    (short_power hu A hc hu' (T := S) (r := 0) (d := S) le_rfl (by simp) (by simp [power,zero_box]))

include hu hc in
theorem windows (hp : PredictableField F u) {n C : ℝ≥0∞} (hn : n ≠ ∞) (hC : C ≠ ∞)
    (hx : ∀ S ω, power S univ u ω ≤ n)
    (h : ∀ S ≤ T, (∫⁻ ω, power S univ u ω ∂P) ≤ C * ∫⁻ ω, power S U (drive A S c u) ω ∂P) :
    ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, vecTest u ω p = 0 := by
  have hfin (S) : (∫⁻ ω, power S univ u ω ∂P) ≠ ∞ :=
    ne_top_of_le_ne_top (by simpa using hn : (∫⁻ _ : Ω, n ∂P) ≠ ∞) (lintegral_mono (hx S))
  have he := all_windows (N := T) (B := L ^ 2 * heatNorm T) hC hfin
    (by simp [power,zero_box]) (fun r S d hS hd hr =>
      (h S hS).trans (mul_le_mul_right (short_power hu A hc hp hS hd hr) _))
  filter_upwards [(lintegral_eq_zero_iff (power_meas (H := u) hp T univ)).mp he]
    with ω hw using power_zero hp hw

end Unified.Theory10
