import Unified.Local16.HitSamplingActual14
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
namespace SHEG14.FirstHit

def samplingTau (u : ℝ≥0) : ℝ≥0 :=
  ((u:ℝ)/(1+|Real.log (u:ℝ)|)^2).toNNReal

def samplingEta (u : ℝ≥0) (b : ℝ) : ℝ := (u:ℝ)^b

def samplingDelta (u : ℝ≥0) (b a : ℝ) : ℝ≥0 :=
  ((samplingEta u b)^(1/a)).toNNReal

def samplingCount (u : ℝ≥0) (b a : ℝ) : ℕ :=
  ⌊(samplingTau u:ℝ)/(samplingDelta u b a:ℝ)⌋₊

theorem samplingTau_eq (u : ℝ≥0) :
    (samplingTau u:ℝ) = (u:ℝ)/(1+|Real.log (u:ℝ)|)^2 := by
  rw [samplingTau,Real.coe_toNNReal _ (by positivity)]

theorem samplingTau_pos {u : ℝ≥0} (hu : 0 < u) : 0 < samplingTau u := by
  rw [← NNReal.coe_pos,samplingTau_eq]
  positivity

theorem samplingTau_le (u : ℝ≥0) : samplingTau u ≤ u := by
  rw [← NNReal.coe_le_coe,samplingTau_eq]
  exact div_le_self u.coe_nonneg (by nlinarith [abs_nonneg (Real.log (u:ℝ))])

theorem samplingEta_pos {u : ℝ≥0} (hu : 0 < u) (b : ℝ) :
    0 < samplingEta u b := Real.rpow_pos_of_pos hu _

theorem samplingEta_le_one {u : ℝ≥0} (hu : u ≤ 1) {b : ℝ} (hb : 0 ≤ b) :
    samplingEta u b ≤ 1 := Real.rpow_le_one u.coe_nonneg hu hb

theorem samplingDelta_pos {u : ℝ≥0} (hu : 0 < u) (b a : ℝ) :
    0 < samplingDelta u b a := by
  rw [samplingDelta,Real.toNNReal_pos]
  exact Real.rpow_pos_of_pos (samplingEta_pos hu _) _

/-- The floor defining J gives exactly the finite-grid bound used in the
actual hit theorem, with no rounding in the physical durations. -/
theorem samplingCount_mul_le {u : ℝ≥0} (hu : 0 < u) (b a : ℝ) :
    (samplingCount u b a:ℝ≥0)*samplingDelta u b a ≤ samplingTau u := by
  have hd : 0 < (samplingDelta u b a:ℝ) := samplingDelta_pos hu _ _
  have h := Nat.floor_le (show 0 ≤ (samplingTau u:ℝ)/(samplingDelta u b a:ℝ) by positivity)
  rw [← NNReal.coe_le_coe]
  push_cast
  exact (le_div_iff₀ hd).mp h

theorem actual_sampling_grid_range {u : ℝ≥0} (hu : 0 < u) (b a : ℝ) (s1 : ℝ≥0)
    (i : Fin (samplingCount u b a)) :
    let v := sampleGrid s1 u (samplingDelta u b a) (samplingCount u b a)
    let T := sampleTerminal s1 u (samplingTau u)
    s1+u ≤ v i ∧ v i ≤ T ∧ (samplingTau u:ℝ) ≤ ((T-v i:ℝ≥0):ℝ) ∧
      ((T-v i:ℝ≥0):ℝ) ≤ 2*(samplingTau u:ℝ) :=
  sampleGrid_range s1 u (samplingDelta u b a) (samplingTau u) (samplingCount_mul_le hu b a) i

end SHEG14.FirstHit
#print axioms SHEG14.FirstHit.samplingCount_mul_le
#print axioms SHEG14.FirstHit.actual_sampling_grid_range
