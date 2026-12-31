import DotBias6.WhiteQCov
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

theorem white_noise_Q    (hx : WhitePath W (.regularized ξ hξ A hI hB hFull) γ μ X u)
    (hy : WhitePath W (.regularized ξ hξ A hI hB hFull) γ ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d) (T : ℝ≥0) (B : Fin ι → NoiseSet) :
    let Z := ratio X Y d
    let Q := Bias.law P Z T
    let R := whiteRelative A ξ γ X Y u v
    let H := whiteShiftField R
    let ρ := fun n => liftStop T (whiteStage Z H T n)
    let M := fun i => cap (Theory05.Walsh.shifted W B H i) T
    (∀ i r ω, √2 * observations W B i (min r T) ω =
      √2 * M i r ω + 2 * cov (mask (B i)) R (min r T) ω) ∧
    (∀ i, Adapted F (M i) ∧ M i 0 = 0 ∧ ∀ᵐ ω ∂Q, Continuous (fun r => M i r ω)) ∧
    IsLocalizingSequence F ρ Q ∧
    ∀ n, (∀ i, Martingale (stoppedProcess (M i) (ρ n)) F Q) ∧
      ∀ i k, Martingale (stoppedProcess
        (fun r ω => M i r ω * M k r ω - clock B i k (min r T)) (ρ n)) F Q := by
  intro Z Q R H ρ M
  let τ := whiteStage Z H T
  obtain ⟨hs,ht,hm',hc⟩ := white_stages hx hy ho hd he T
  have heq (Y : ℝ≥0 → Ω → ℝ) (n) :
      stoppedProcess (cap Y T) (ρ n) = stoppedProcess Y (τ n) := by
    have h (t) : cap Y T t = cap Y T (min t T) := by simp [cap,min_assoc]
    rw [show ρ n = liftStop T (τ n) from rfl,lift_stop_eq h (ht n)]
    funext t ω
    have he : timeCap (τ n ω) t ≤ T := WithTop.coe_le_coe.mp (by
      rw [cap_coe];exact (min_le_right ..).trans (ht n ω))
    change Y (min (timeCap (τ n ω) t) T) ω = Y (timeCap (τ n ω) t) ω
    rw [min_eq_left he]
  refine ⟨?_,?_,lift_local hs hm' hc,?_⟩
  · intro i r ω
    unfold M cap Theory05.Walsh.shifted
    rw [mul_sub,shift_normalization]
    ring
  · intro i
    have p : PredictableField F H := measurable_const.mul (white_relative_pred hI.measurableSet hx hy)
    let J := stopField (fun _ : Ω => (T:WithTop ℝ≥0)) H
    have j : PredictableField F J := p.stopField (isStoppingTime_const F T)
    have f : LocallySquareIntegrable Q J := by
      intro t
      unfold J
      rw [pathEnergy_stopField]
      filter_upwards [(white_relative_finite hx hy ho hd he T).2.2] with ω h
      have hp := (white_relative_finite hx hy ho hd he T).1
      have hf : pathEnergy H T ω ≠ ∞ := (read_two p T ω).mp
        (((read_two hp T ω).mpr h).const_mul (√2))
      exact ne_top_of_le_ne_top hf (pathEnergy_mono H ω (show timeCap (T:WithTop ℝ≥0) t ≤ T by
        exact WithTop.coe_le_coe.mp (by rw [cap_coe]; exact min_le_right ..)))
    have hac : Q ≪ P := withDensity_absolutelyContinuous _ _
    have hm' := mask_local F P (B i)
    have hl : LocallySquareIntegrable Q (mask (B i)) :=
      fun t => (hm' t).filter_mono hac.ae_le
    have ha : Adapted F (cov (mask (B i)) J) := by
      exact cov_adapted (mask_pred F (B i)) j
    have hg : ∀ᵐ ω ∂Q, Continuous (fun t => cov (mask (B i)) J t ω) :=
      cov_cont regular (mask_pred F (B i)) j hl f
    have eq : M i = fun t ω =>
        observations W B i (min t T) ω - cov (mask (B i)) J (min t T) ω := by
      funext t ω
      unfold J
      rw [cov_stop_before _ _ (ω:=ω) (WithTop.coe_le_coe.mpr (min_le_right t T))]
      rfl
    refine ⟨?_,?_,?_⟩
    · rw [eq]
      exact fun t => (((observations_adapted W B i) (min t T)).sub (ha (min t T))).mono
        (F.mono (min_le_left t T)) le_rfl
    · simp only [M,cap,min_eq_left (show (0:ℝ≥0) ≤ T from bot_le),shifted_zero]
    · rw [eq]
      filter_upwards [hg] with ω g
      exact (((localIntegral_spec W (mask_pred F (B i)) hm').1.1 ω).sub g).comp
        (continuous_id.min continuous_const)
  · intro n
    obtain ⟨hu,hv⟩ := white_noise_cut hx hy ho hd he T (k:=(n:ℝ)+2)
      (by linarith [Nat.cast_nonneg (α:=ℝ) n]) (hs n)
      (fun _ => min_le_left ..) n (fun _ => min_le_right ..) B
    exact ⟨fun i => by unfold M;rw [heq];exact hu i,fun i k => by
      let N := Theory05.Walsh.shifted W B H
      let Y := fun r ω => N i r ω * N k r ω - clock B i k r
      change Martingale (stoppedProcess (cap Y T) (ρ n)) F Q
      rw [heq]
      exact hv i k⟩
#print axioms white_noise_Q
end DotBias6
