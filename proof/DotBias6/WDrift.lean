import DotBias6.WPair
import Unified.TailWhite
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


variable {r b : ℝ≥0} {R : Theory05.Walsh.Field Ω}

theorem gram_nonneg_bound {x y z : ℝ} (hx : 0 ≤ x)
    (h : ∀ a : ℝ, 0 ≤ y + 2*a*z + a^2*x) : z^2 ≤ x*y := by
  rcases hx.eq_or_lt with h0|h0
  · subst x
    by_cases hz : z = 0
    · simp [hz]
    have ht := h (-(y+1)/(2*z))
    rw [show 2*(-(y+1)/(2*z))*z = -(y+1) by field_simp] at ht
    linarith
  · have ht := h (-z/x)
    field_simp at ht
    nlinarith

theorem cov_stop_bound (p : PredictableField F H) (hp : PredictableField F R)
    {ω : Ω} (hz : ∀ s y, s ∉ Ioc r b → H s ω y = 0)
    (ht : t ≤ T) (hf : pathEnergy H T ω ≠ ∞)
    {a : ℝ} (ha : 0 ≤ a) (hA : Tail.clock 2 r b R ω ≤ ENNReal.ofReal a) :
    (cov H (whiteShiftField R) t ω)^2 ≤ 2*a * realEnergy H T ω := by
  let J := Tail.window r b R
  have hj : PredictableField F J := hp.timeWindow r b
  have hk : pathEnergy J t ω ≤ ENNReal.ofReal a := by
    rw [← Tail.scalar_energy]
    rw [Tail.clock_two] at hA
    exact (Tail.energy_window_le r b R t ω).trans hA
  have hf' := ne_top_of_le_ne_top hf (pathEnergy_mono H ω ht)
  have hm := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hk
  have hc : cov H R t ω = cov H J t ω := by
    unfold cov
    apply integral_congr_ae
    filter_upwards with z
    by_cases h : z.1.toNNReal ∈ Ioc r b
    · simp [readAt,J,Tail.window,h]
    · simp [readAt,J,Tail.window,h,hz _ _ h]
  have hg : (cov H J t ω)^2 ≤ energy H t ω * energy J t ω := by
    apply gram_nonneg_bound (show 0 ≤ energy H t ω from ENNReal.toReal_nonneg)
    intro u
    rw [← pair_formula hj p hm hf' u]
    exact ENNReal.toReal_nonneg
  have hb : energy H t ω * energy J t ω ≤ realEnergy H T ω * a :=
    mul_le_mul (ENNReal.toReal_mono hf (pathEnergy_mono H ω ht))
      ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hk).trans_eq (ENNReal.toReal_ofReal ha))
      ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hs := congrArg (fun y : ℝ => y^2) (shift_normalization R H t ω)
  rw [mul_pow,Real.sq_sqrt (by norm_num),mul_pow,hc] at hs
  linarith [hg.trans hb]

#print axioms gram_nonneg_bound
#print axioms cov_stop_bound
end DotBias6
