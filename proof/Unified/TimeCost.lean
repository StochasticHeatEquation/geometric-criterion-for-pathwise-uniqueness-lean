import Unified.TimeRaw

open MeasureTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Shift
open Unified.Stable

variable {Ω : Type*} {g : Ω × Point → ℝ} {a : Index}

theorem spent_shift (a : Index) (g : Ω × Point → ℝ) (τ : Ω → ℝ≥0) (ω : Ω) (T : ℝ≥0) :
    spent a (shifted τ g) ω T =
      ∫⁻ p in {p : Point | τ ω < p.1 ∧ p.1 ≤ τ ω + T}, cost (g (ω,p)) ∂intensity a := by
  have he := map_shift (intensity a) (τ ω) T
  rw [intensity_shift] at he
  unfold spent shifted
  rw [← (translate_embed (τ ω)).lintegral_map (fun p => cost (g (ω,p))),he]

/-- Pathwise time translation costs no more than the original, longer interval. -/
theorem spent_shift_le (a : Index) (g : Ω × Point → ℝ) (τ : Ω → ℝ≥0) (ω : Ω) (T : ℝ≥0) :
    spent a (shifted τ g) ω T ≤ spent a g ω (τ ω + T) := by
  rw [spent_shift]
  exact lintegral_mono_set (fun _ hp => hp.2)

theorem cost_shift [MeasurableSpace Ω] {P : Measure Ω}
    (hg : LocalCost a P g) (τ : Ω → ℝ≥0) : LocalCost a P (shifted τ g) := by
  intro T
  filter_upwards [ae_all_iff.mpr fun n : ℕ => hg n] with ω hw
  obtain ⟨n,hn⟩ := exists_nat_gt (τ ω + T)
  exact (spent_shift_le a g τ ω T).trans_lt ((spent_mono a g ω hn.le).trans_lt (hw n))

end Unified.Shift
#print axioms Unified.Shift.cost_shift
