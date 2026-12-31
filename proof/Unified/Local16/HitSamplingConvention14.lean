import Unified.Local16.HitSamplingGrid14
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
namespace SHEG14.FirstHit

def meshSize (i : ℕ) : ℝ≥0 := ((2:ℝ≥0)^i)⁻¹
def samplingUnit (i : ℕ) (D0 : ℝ≥0) : ℝ≥0 := meshSize i/D0
def samplingS1 (t : ℝ≥0) (i : ℕ) (D0 : ℝ≥0) := t-meshSize i+samplingUnit i D0

theorem meshSize_pos (i : ℕ) : 0 < meshSize i :=
  inv_pos.mpr (pow_pos (by norm_num) _)
theorem meshSize_le_one (i : ℕ) : meshSize i ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1:ℝ≥0) ≤ 2))
theorem samplingUnit_pos (i : ℕ) {D0 : ℝ≥0} (hD0 : 4 ≤ D0) :
    0 < samplingUnit i D0 := div_pos (meshSize_pos i) (lt_of_lt_of_le (by norm_num) hD0)
theorem samplingUnit_le_one (i : ℕ) {D0 : ℝ≥0} (hD0 : 4 ≤ D0) :
    samplingUnit i D0 ≤ 1 :=
  (div_le_self (show 0 ≤ meshSize i from bot_le) ((by norm_num : (1:ℝ≥0) ≤ 4).trans hD0)).trans
    (meshSize_le_one i)

theorem samplingTerminal_le_time (t : ℝ≥0) (i : ℕ) {D0 : ℝ≥0}
    (ht : 5/4 ≤ t) (hD0 : 4 ≤ D0) :
    sampleTerminal (samplingS1 t i D0) (samplingUnit i D0) (samplingTau (samplingUnit i D0)) ≤ t := by
  let h := meshSize i
  let q := samplingUnit i D0
  have hp : 0 < D0 := lt_of_lt_of_le (by norm_num) hD0
  have h4 : 4*q ≤ h := by
    change 4*(h/D0) ≤ h
    rw [← mul_div_assoc,div_le_iff₀ hp]
    rw [mul_comm h D0]
    exact mul_le_mul_of_nonneg_right hD0 (show 0 ≤ h from bot_le)
  have ht' : h ≤ t := (meshSize_le_one i).trans ((show (1:ℝ≥0) ≤ 5/4 by exact_mod_cast (show (1:ℝ) ≤ 5/4 by norm_num)).trans ht)
  have hs : q+q+2*samplingTau q ≤ h := by
    calc
      _ ≤ q+q+2*q := add_le_add_right (mul_le_mul_of_nonneg_left (samplingTau_le q) (by norm_num)) _
      _ = 4*q := by ring
      _ ≤ _ := h4
  calc
    _ = t-h+(q+q+2*samplingTau q) := by unfold sampleTerminal samplingS1; dsimp only [h,q]; ring
    _ ≤ t-h+h := add_le_add_right hs _
    _ = t := tsub_add_cancel_of_le ht'

end SHEG14.FirstHit
#print axioms SHEG14.FirstHit.samplingTerminal_le_time
