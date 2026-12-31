import Unified.Theory10.HeatTest
import Unified.Duhamel

open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace SHEUnified.R2
open Unified Unified.Theory10 Unified.Stable

/-- Restart a deterministic terminal test. Both endpoint identities
are explicit, including the case of a zero-length interval. -/
theorem free_test_composition
    {s t : ℝ≥0} (hst : s ≤ t) {φ : ℝ → ℝ} {B : ℝ}
    (hφ : Measurable φ) (hB : ∀ y, ‖φ y‖ ≤ B) {r : ℝ≥0} (hr : r ≤ s) (y : ℝ) :
    heatTest s (fun z => heatTest t φ (s,z)) (r,y) = heatTest t φ (r,y) := by
  rcases hst.eq_or_lt with e|h
  · subst t
    have he : (fun z => heatTest s φ (s,z)) = φ := by
      funext z
      simp [heatTest]
    rw [he]
  rcases hr.eq_or_lt with e|hl
  · subst r
    simp [heatTest]
  simp only [heatTest,ite_eq_right hl.ne,ite_eq_right h.ne,
    ite_eq_right (hl.trans h).ne,backwardTest]
  rw [Unified.Absorption.smooth_semigroup
    (sub_pos.mpr (NNReal.coe_lt_coe.mpr hl)) (sub_pos.mpr (NNReal.coe_lt_coe.mpr h)) hφ hB,
    show (s:ℝ)-r + ((t:ℝ)-s) = (t:ℝ)-r by ring]

theorem free_test_at_cut
    (s t : ℝ≥0) {φ : ℝ → ℝ} {B : ℝ} (hφ : Measurable φ) (hB : ∀ y, ‖φ y‖ ≤ B) :
    Measurable (fun z => heatTest t φ (s,z)) ∧ ∀ z, ‖heatTest t φ (s,z)‖ ≤ B := by
  exact ⟨(heatTest_meas t hφ).comp measurable_prodMk_left,
    fun z => heatTest_bound t hφ hB (s,z)⟩

end SHEUnified.R2
