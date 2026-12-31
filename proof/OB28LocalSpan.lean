import OB28LocalEvery

noncomputable section
open MeasureTheory Filter Topology ProbabilityTheory SheTheorem Unified
open Unified.Couple Local16 Stable
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open SHEClosed.Actual (amplitude amplitude_pred)
open scoped NNReal ENNReal
namespace SHEUnified.DC30
universe v
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {α γ k c C : ℝ} {J : ℕ}

def zoomSpan (i : ℕ) := (meshScale i : ℝ)/2

theorem span_pos (i : ℕ) : 0 < zoomSpan i := by
  unfold zoomSpan meshScale
  positivity

theorem span_le_one (i : ℕ) : zoomSpan i ≤ 1 := by
  have h : (meshScale i : ℝ) ≤ 1 := by
    simp only [meshScale, NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_ofNat]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  unfold zoomSpan
  linarith

theorem mesh_duration {i : ℕ} (hi : 1 ≤ i) (hj : i ≤ J) :
    (meshTime J (i-1) : ℝ) = (meshTime J i : ℝ) + 2 * zoomSpan i := by
  have h (n m : ℕ) (h : m ≤ n) : meshScale n ≤ meshScale m := by
    unfold meshScale
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (pow_le_pow_right₀ (by norm_num) h)
  have he : (meshScale (i-1) : ℝ) = 2*(meshScale i : ℝ) := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    simp [meshScale,pow_succ]
    <;> ring
  unfold meshTime zoomSpan
  rw [NNReal.coe_sub (h J (i-1) (by omega)),NNReal.coe_sub (h J i hj),he]
  ring

def lowerZoom (J : ℕ) (a c r z : ℝ) := min z (r*(c*(meshScale J : ℝ)^a))

def upperBarrier (a z : ℝ) := Real.log (z/2^a)

theorem lowerZoom_range {a c r z : ℝ} (J : ℕ)
    (hz : 0 < z) (hr : 0 < r) (hc : 0 < c) :
    0 < lowerZoom J a c r z ∧ lowerZoom J a c r z ≤ z := by
  unfold lowerZoom
  exact ⟨lt_min hz (by unfold meshScale; positivity),min_le_left ..⟩

theorem zoom_mass_bounds {a c r z M d : ℝ}
    (ha : 0 ≤ a) (hz : 0 < z) (hr : 0 < r) (hc : 0 < c)
    (h : c*(meshScale J : ℝ)^a ≤ d) (i : ℕ)
    (hlo : r*d ≤ M) (hhi : M < Real.exp (upperBarrier a z) * (meshScale i : ℝ)^a) :
    lowerZoom J a c r z ≤ M/(zoomSpan i)^a ∧ M/(zoomSpan i)^a ≤ z := by
  have hp := span_pos i
  have hx : 0 < (meshScale i : ℝ) := by unfold meshScale; positivity
  have hm := (lowerZoom_range (a := a) J hz hr hc).1
  constructor
  · rw [le_div_iff₀ (by positivity)]
    exact (mul_le_of_le_one_right hm.le (Real.rpow_le_one hp.le (span_le_one i) ha)).trans
      ((min_le_right ..).trans ((mul_le_mul_of_nonneg_left h hr.le).trans hlo))
  · rw [div_le_iff₀ (by positivity)]
    refine hhi.le.trans_eq ?_
    rw [upperBarrier,Real.exp_log (by positivity),zoomSpan,Real.div_rpow hx.le (by norm_num)]
    ring

end SHEUnified.DC30
end
#check SHEUnified.DC30.span_pos
#print axioms SHEUnified.DC30.span_pos
#check SHEUnified.DC30.span_le_one
#print axioms SHEUnified.DC30.span_le_one
#check SHEUnified.DC30.mesh_duration
#print axioms SHEUnified.DC30.mesh_duration
#check SHEUnified.DC30.lowerZoom_range
#print axioms SHEUnified.DC30.lowerZoom_range
#check SHEUnified.DC30.zoom_mass_bounds
#print axioms SHEUnified.DC30.zoom_mass_bounds
