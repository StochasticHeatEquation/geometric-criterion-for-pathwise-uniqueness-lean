import DotBias6.MarkedScalar
import DotBias6.WTerminal
open Theory05.Walsh Theory05.Levy
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open SheTheorem Unified Unified.Local16 Unified.Couple
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual.Tight.Series (WhitePath)
open scoped NNReal ENNReal
noncomputable section
namespace DotBias6

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {W : WhiteNoise P F} {c : Scheme 2} {γ d : ℝ} {s t T : ℝ≥0}

open SHEClosed.Actual
variable {ξ : ℝ} {A : Set ℝ} {hξ : 0 < ξ} {hI : A.OrdConnected}
  {hB : (2:ℝ) < 2 → Bornology.IsBounded A} {hFull : (2:ℝ) = 2 → A = univ}


open Theory05.Walsh.Grid
variable {σ : Ω → WithTop ℝ≥0}

variable {H J : Theory05.Walsh.Field Ω} {ι : ℕ}



theorem gauss_budget_real {a b l x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hl : 0 < l) (hy : 0 ≤ y) (hx : x ≤ y) (he : l^2*x ≤ (32 + 8*a)*b*y) :
    x ≤ 32 * budget 2 l b a * y := by
  have h : budget 2 l b a = b/l^2 + (√b*√a)/l := by
    rw [budget,show (2:ℝ)-1 = 1 by norm_num,Real.rpow_neg hl.le,Real.rpow_two,
      Real.rpow_neg hl.le,Real.rpow_one,← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow]
    ring
  rw [h]
  by_cases hc : √b*√a ≤ l
  · apply le_of_mul_le_mul_left _ (sq_pos_of_pos hl)
    refine he.trans ?_
    have ht : a*b ≤ l*(√b*√a) := by
      have hp := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ √b*√a)
      rw [← sq,mul_pow,Real.sq_sqrt ha,Real.sq_sqrt hb] at hp
      rwa [mul_comm a]
    have hu := mul_le_mul_of_nonneg_right ht hy
    field_simp
    <;> nlinarith [mul_nonneg hb hy,mul_nonneg (mul_nonneg ha hb) hy]
  · have h1 : 1 ≤ √b*√a/l := (one_le_div hl).mpr (le_of_not_ge hc)
    exact hx.trans (le_mul_of_one_le_left hy (by linarith [show 0 ≤ b/l^2 by positivity]))

theorem gauss_budget {a b l : ℝ} {x y : ℝ≥0∞} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hl : 0 < l) (hy : y ≠ ∞) (hx : x ≤ y)
    (he : ENNReal.ofReal l ^ 2 * x ≤ (32 + 8*ENNReal.ofReal a) * ENNReal.ofReal b * y) :
    x ≤ ENNReal.ofReal (32 * budget 2 l b a) * y := by
  have hfin : (32 + 8*ENNReal.ofReal a) * ENNReal.ofReal b * y ≠ ∞ := by finiteness
  have h := ENNReal.toReal_mono hfin he
  rw [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal hl.le,ENNReal.toReal_mul,
    ENNReal.toReal_mul,ENNReal.toReal_add (by norm_num) (by finiteness),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ha,ENNReal.toReal_ofReal hb,ENNReal.toReal_ofNat,ENNReal.toReal_ofNat] at h
  have hu := gauss_budget_real ha hb hl ENNReal.toReal_nonneg (ENNReal.toReal_mono hy hx) h
  have hl' := ENNReal.ofReal_le_ofReal hu
  rw [ENNReal.ofReal_toReal (ne_top_of_le_ne_top hy hx),ENNReal.ofReal_mul'
    ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hy] at hl'
  exact hl'

#print axioms gauss_budget
end DotBias6
