import DotBias6.WhiteNoiseQ
import DotBias6.WhiteProbeCut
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

theorem white_probe_Q    (hx : WhitePath W (.regularized ξ hξ A hI hB hFull) γ μ X u)
    (hy : WhitePath W (.regularized ξ hξ A hI hB hFull) γ ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d) (T : ℝ≥0) (B : Fin ι → NoiseSet)
    (b : Fin ι → ℝ) (a : ℝ) :
    let Z := ratio X Y d
    let Q := Bias.law P Z T
    let H := whiteShiftField (whiteRelative A ξ γ X Y u v)
    let M := Theory05.Walsh.shifted W B H
    Martingale (cap (Theory05.Walsh.probe (project M b) (quad (clock B) b) a) T) F Q := by
  intro Z Q H M
  have hQ : IsProbabilityMeasure Q := by
    obtain ⟨hm,hp,h0,_⟩ := white_ratio hx hy ho hd he
    exact Bias.probability hm hp h0 T
  let τ := whiteStage Z H T
  let ρ := fun n => liftStop T (τ n)
  let U (z : ℝ) := cap (Theory05.Walsh.probe (project M b) (quad (clock B) b) z) T
  obtain ⟨hs,ht,hm,hc⟩ := white_stages hx hy ho hd he T
  have hM := (white_noise_Q hx hy ho hd he T B).2.1
  have hu (z : ℝ) (n : ℕ) : Martingale (stoppedProcess (U z) (ρ n)) F Q := by
    have h (t) : U z t = U z (min t T) := by simp only [U,cap,min_assoc,min_self]
    have eq : stoppedProcess (U z) (τ n) =
        stoppedProcess (Theory05.Walsh.probe (project M b) (quad (clock B) b) z) (τ n) := by
      funext t ω
      have he : timeCap (τ n ω) t ≤ T := WithTop.coe_le_coe.mp (by
        rw [cap_coe];exact (min_le_right ..).trans (ht n ω))
      unfold U stoppedProcess cap
      rw [show (min (↑t) (τ n ω)).untopA = timeCap (τ n ω) t from rfl,min_eq_left he]
    rw [show ρ n = liftStop T (τ n) from rfl,lift_stop_eq h (ht n),eq]
    exact white_probe_cut hx hy ho hd he T (k:=(n:ℝ)+2)
      (by linarith [Nat.cast_nonneg (α:=ℝ) n]) (hs n)
      (fun _ => min_le_left ..) n (fun _ => min_le_right ..) B b z
  have hl : PairLocal (U a) (U (2*a)) F Q :=
    ⟨ρ,lift_local hs hm hc,fun n => ⟨hu a n,hu (2*a) n⟩⟩
  have h0 (z) : U z 0 = fun _ => 1 := by
    funext ω
    simp [U,cap,Theory05.Walsh.probe,project,M,shifted_zero,quad,clock_zero]
  have ha : StronglyAdapted F (U a) := by
    intro t
    have hp : Measurable[F t] (project M b (min t T)) :=
      Finset.measurable_fun_sum _ fun i _ => ((hM i).1 t).const_mul (b i)
    exact (((hp.const_mul a).sub measurable_const).exp).stronglyMeasurable
  refine (hl.true_of_square ha (h0 _) (h0 _) (fun _ _ => (exp_pos _).le)
    (fun _ _ => (exp_pos _).le) (exp_pos (a^2 * quad (clock B) b T)) ?_).1
  intro t ω
  unfold U cap Theory05.Walsh.probe
  rw [sq,← Real.exp_add,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_left (clock_mono B b (min_le_right t T)) (sq_nonneg a)]

#print axioms white_probe_Q
end DotBias6
