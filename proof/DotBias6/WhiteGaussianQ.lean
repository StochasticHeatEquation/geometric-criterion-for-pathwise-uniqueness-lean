import DotBias6.WhiteProbeQ
import DotBias6.WhiteGaussianProbe
import DotBias6.WhiteQPaths
import DotBias6.WhiteTail
import Unified.Theory05.ProductJoint
import Unified.Local16.Relative
import Unified.Theory05.WalshApplication
import Unified.Theory05.GridIto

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

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem probe_gaussian {M : Fin ι → ℝ≥0 → Ω → ℝ} (B : Fin ι → NoiseSet)
    (b : Fin ι → ℝ) (hst : s ≤ t) (ht : t ≤ T)
    {E : Set Ω} (hE : MeasurableSet[F s] E)
    (hM : ∀ i, Adapted F (cap (M i) T))
    (hm : ∀ a : ℝ, Martingale (cap (Theory05.Walsh.probe (project M b) (quad (clock B) b) a) T) F P) :
    (P.restrict E).map (increment M b s t) =
      P E • gaussianReal 0 ⟨gram (fun i => window (B i) s t) b,gram_nonneg _ _⟩ := by
  have hh : Measurable (increment M b s t) := by
    have h (i r) (hr : r ≤ T) : Measurable (M i r) := by
      have hi : Measurable (M i (min r T)) := (hM i r).mono (F.le r) le_rfl
      rw [min_eq_left hr] at hi
      exact hi
    exact Finset.measurable_fun_sum _ fun i _ =>
      measurable_const.mul ((h i t ht).sub (h i s (hst.trans ht)))
  apply gaussian_from_probe hh
  intro a
  have h := hm a
  refine Eq.trans ?_ (ratio_lintegral h (fun _ _ => (exp_pos _)) hst hE)
  refine lintegral_congr (fun ω => ?_)
  simp only [Theory05.Walsh.probe,cap,min_eq_left ht,min_eq_left (hst.trans ht),← Real.exp_sub]
  have hvar := (quad_diff (clock B) b s t).trans (window_variance B b hst)
  apply congrArg ENNReal.ofReal
  apply congrArg Real.exp
  change a * increment M b s t ω - a^2 * gram (fun i => window (B i) s t) b / 2 = _
  rw [← hvar]
  have hinc : increment M b s t ω = project M b t ω - project M b s ω := by
    simp only [increment,project,mul_sub,Finset.sum_sub_distrib]
  rw [hinc]
  ring

theorem white_gaussian_Q    (hx : WhitePath W (.regularized ξ hξ A hI hB hFull) γ μ X u)
    (hy : WhitePath W (.regularized ξ hξ A hI hB hFull) γ ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d) (T : ℝ≥0) (B : Fin ι → NoiseSet)
    (b : Fin ι → ℝ) (hst : s ≤ t) (ht : t ≤ T)
    {E : Set Ω} (hE : MeasurableSet[F s] E) :
    let Z := ratio X Y d
    let Q := Bias.law P Z T
    let H := whiteShiftField (whiteRelative A ξ γ X Y u v)
    let M := Theory05.Walsh.shifted W B H
    (Q.restrict E).map (increment M b s t) =
      Q E • gaussianReal 0 ⟨gram (fun i => window (B i) s t) b,gram_nonneg _ _⟩ := by
  intro Z Q H M
  have hQ : IsProbabilityMeasure Q := (white_mass_bias hx hy ho hd he T).1
  have hM := (white_noise_Q hx hy ho hd he T B).2.1

  exact probe_gaussian B b hst ht hE (fun i => (hM i).1)
    (fun a => white_probe_Q hx hy ho hd he T B b a)

#print axioms probe_gaussian
#print axioms white_gaussian_Q
end DotBias6
