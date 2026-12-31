import Unified.L15Boundary.PaperTransfer

/-! The two one-point bounds in the detection application, with the
thresholds and the starting event left unchanged. -/

open MeasureTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace SHEUnified.PairFive.Repair
universe u

variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {q H a K A h c C : ℝ} (d : Trial P F q H a K A h)

def Trial.gate : Ω → ℝ := d.cut.indicator (fun _ => (1:ℝ))

theorem Trial.upper_on_cut (hc : 0 < c) (hH : 0 < H) (hh : 0 < h)
    (me : MeasurableSet (d.success c C))
    (off : ∀ᵐ z ∂P, z ∉ d.cut → d.M d.t z = 0) :
    ∀ᵐ z ∂P, P[d.hit c C | F d.t] z ≤ terminalCost c H * A * h^a * d.gate z := by
  filter_upwards [d.conditional hc hH hh me,d.exitBound,off] with z cond start outside
  by_cases hz : z ∈ d.cut
  · rw [Trial.gate,Set.indicator_of_mem hz,mul_one,mul_assoc]
    exact cond.trans (mul_le_mul_of_nonneg_left start (terminalCost_pos hc H).le)
  · rw [Trial.gate,Set.indicator_of_notMem hz,mul_zero]
    rw [outside hz,mul_zero] at cond
    exact cond

set_option maxHeartbeats 1500000 in
/-- Only the plus sign needs this lower bound. Obtain it by a tower
calculation at the genuine earlier cut, not from the pair bound. -/
theorem Trial.lower_before_cut {b m₀ p : ℝ}
    (hb : 0 < b) (hm : 0 < m₀) (hp : 0 < p) (hh : 0 < h)
    (onCut : ∀ᵐ z ∂P, z ∈ d.cut → m₀ * h^a ≤ d.M d.t z)
    (transfer : ∀ᵐ z ∂P, b * d.M d.t z ≤ P[d.hit c C | F d.t] z)
    (starts : ∀ᵐ z ∂P, 0 < d.w z →
      p ≤ P[d.gate | F (d.t - h.toNNReal)] z) :
    0 < b * m₀ * p ∧ ∀ᵐ z ∂P, 0 < d.w z →
      b * m₀ * p * h^a ≤ P[d.hit c C | F (d.t - h.toNNReal)] z := by
  refine ⟨by positivity,?_⟩
  let s := d.t - h.toNNReal
  let B := b * (m₀ * h^a)
  have pos : 0 ≤ B := by
    unfold B
    positivity
  have cut : B • d.gate ≤ᵐ[P] P[d.hit c C | F d.t] := by
    filter_upwards [onCut,transfer,d.mn d.t ⟨le_rfl,d.time⟩] with z low bound nn
    rw [Pi.smul_apply,smul_eq_mul]
    by_cases hz : z ∈ d.cut
    · rw [Trial.gate,Set.indicator_of_mem hz,mul_one]
      exact (mul_le_mul_of_nonneg_left (low hz) hb.le).trans bound
    · rw [Trial.gate,Set.indicator_of_notMem hz,mul_zero]
      exact (mul_nonneg hb.le nn).trans bound
  have gateInt : Integrable d.gate P :=
    (integrable_const (μ := P) (1:ℝ)).indicator (F.le d.t _ d.mc)
  have mono := condExp_mono (m := F s) (Integrable.smul B gateInt)
    integrable_condExp cut
  have pull := condExp_smul (μ := P) B d.gate (F s)
  have tower : P[P[d.hit c C | F d.t] | F s] =ᵐ[P] P[d.hit c C | F s] :=
    condExp_condExp_of_le (F.mono (show s ≤ d.t from tsub_le_self ..)) (F.le d.t)
  filter_upwards [starts,mono,pull,tower] with z early mid lift iter
  intro hz
  rw [lift,Pi.smul_apply,smul_eq_mul,iter] at mid
  have scale : b * m₀ * p * h^a = B * p := by
    unfold B
    ring
  rw [scale]
  exact (mul_le_mul_of_nonneg_left (early hz) pos).trans mid

end SHEUnified.PairFive.Repair
