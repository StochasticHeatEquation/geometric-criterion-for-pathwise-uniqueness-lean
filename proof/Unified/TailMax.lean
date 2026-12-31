import Unified.TailGood
import Unified.TailLayer
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Tail
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {E : Type*} [NormedAddCommGroup E]

open ENNReal
variable [F.IsRightContinuous] [IsFiniteMeasure P] {M : ℝ≥0 → Ω → E} {A : ℝ≥0 → Ω → ℝ≥0∞}

theorem gaussian_max (hs : SquareBound P F M A)
    (hc : ∀ ω, Continuous (fun s => M s ω)) (hz : M 0 = 0)
    (hx : Adapted F (size M)) (ha : Adapted F A)
    (hm : ∀ ω, Monotone (fun s => A s ω)) (hcap : ClockCap A)
    (t : ℝ≥0) {q : ℝ} (hq : 1 ≤ q) :
    (∫⁻ ω, peak (size M) t ω ^ q ∂P) ≤
      ENNReal.ofReal (gaussConst q) * ∫⁻ ω, A t ω ^ (q/2) ∂P := by
  let Y := fun ω => (A t ω) ^ ((1:ℝ)/2)
  have hy : Measurable Y := ((ha t).mono (F.le t) le_rfl).pow_const _
  have he (ω : Ω) : A t ω ^ (q/2) = Y ω ^ q := by
    unfold Y
    rw [← ENNReal.rpow_mul]
    ring_nf
  simp_rw [he]
  apply good_lambda hq (peak_meas hx (detect_cont fun ω => (hc ω).eNorm) t) hy
  intro l δ hl hd
  let L := ENNReal.ofReal l
  let d := ENNReal.ofReal (δ*l) ^ 2
  have hL : ENNReal.ofReal (2*l) = 2*L := by rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat]
  rw [hL]
  let S := {ω | 2*L < peak (size M) t ω ∧ A t ω ≤ d}
  refine (measure_mono (show {ω | 2*L < peak (size M) t ω} ⊆
    {ω | ENNReal.ofReal (δ*l) < Y ω} ∪ S from ?_)).trans
      ((measure_union_le ..).trans (add_le_add le_rfl ?_))
  · intro ω hw
    by_cases h : ENNReal.ofReal (δ*l) < Y ω
    · exact .inl h
    refine .inr ⟨hw,?_⟩
    have hu := pow_le_pow_left₀ (show 0 ≤ Y ω from bot_le) (le_of_not_gt h) 2
    rw [show Y ω ^ 2 = A t ω by
      rw [← ENNReal.rpow_two]; unfold Y; rw [← ENNReal.rpow_mul]; norm_num] at hu
    exact hu
  · apply (ENNReal.mul_le_mul_iff_right (pow_ne_zero 2 (ENNReal.ofReal_pos.mpr hl).ne')
      (ENNReal.pow_ne_top (n:=2) ENNReal.ofReal_ne_top)).mp
    refine (large_small hs hc hz hx ha hm hcap t L d).trans ?_
    rw [← mul_assoc,← mul_assoc]
    apply mul_le_mul_left
    unfold d
    rw [ENNReal.ofReal_mul hd.le, mul_pow, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),
      ENNReal.ofReal_pow hd.le,ENNReal.ofReal_ofNat]
    calc
      _ ≤ 4 * (ENNReal.ofReal δ ^ 2 * ENNReal.ofReal l ^ 2) := mul_le_mul_left (by norm_num) _
      _ = _ := by ring

end Unified.Tail
