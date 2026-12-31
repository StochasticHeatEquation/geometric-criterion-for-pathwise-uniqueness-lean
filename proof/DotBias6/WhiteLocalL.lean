import DotBias6.WhiteLift
import DotBias6.WhiteStage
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

theorem white_local_L    (hx : WhitePath W (.regularized ξ hξ A hI hB hFull) γ μ X u)
    (hy : WhitePath W (.regularized ξ hξ A hI hB hFull) γ ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d) (T : ℝ≥0) :
    let Z := ratio X Y d
    let Q := Bias.law P Z T
    let B := whiteClock A ξ γ X Y u v T
    let L := whiteLog A ξ γ d X Y u v T
    let H := whiteShiftField (whiteRelative A ξ γ X Y u v)
    let ρ := fun n => liftStop T (whiteStage Z H T n)
    IsLocalizingSequence F ρ Q ∧
    ∀ n, CutLaws F Q L B (ρ n) ∧ ∀ t, MemLp (stoppedProcess L (ρ n) t) 2 Q := by
  intro Z Q B L H ρ
  let τ := whiteStage Z H T
  obtain ⟨hm,hp,h0,_⟩ := white_ratio hx hy ho hd he
  have hQ : IsProbabilityMeasure Q := Bias.probability hm hp h0 T
  obtain ⟨hs,ht,hm',hc⟩ := white_stages hx hy ho hd he T
  refine ⟨lift_local hs hm' hc,?_⟩
  have hL (t) : L t = L (min t T) := by
    funext ω; simp [L,whiteLog,whiteClock,min_assoc]
  have hB (t) : B t = B (min t T) := by
    funext ω; simp [B,whiteClock,min_assoc]
  intro n
  have hn : CutLaws F Q L B (τ n) :=
    white_stopped_laws hx hy ho hd he T (k:=(n:ℝ)+2)
      (by linarith [Nat.cast_nonneg (α:=ℝ) n]) (hs n)
      (fun _ => min_le_left ..) n (fun _ => min_le_right ..)
  let V := fun t ω => L t ω ^ 2 - 2 * B t ω
  have hv (t) : V t = V (min t T) := by
    funext ω; unfold V;rw [← hL,← hB]
  have he' (t) : negativeHalf L B t = negativeHalf L B (min t T) := by
    funext ω; unfold negativeHalf;rw [← hL,← hB]
  have eq : stoppedProcess L (ρ n) = stoppedProcess L (τ n) := lift_stop_eq hL (ht n)
  constructor
  · unfold CutLaws ρ
    rw [lift_stop_eq hL (ht n),lift_stop_eq hv (ht n),lift_stop_eq he' (ht n)]
    exact hn
  intro t
  rw [eq,memLp_two_iff_integrable_sq ((hn.1.1 t).mono (F.le t)).aestronglyMeasurable]
  have hi : Integrable (stoppedProcess V (τ n) t) Q := hn.2.1.integrable t
  refine (hi.abs.add (integrable_const (n:ℝ))).mono'
    (((hn.1.1 t).measurable.mono (F.le t) le_rfl).pow_const 2).aestronglyMeasurable ?_
  refine ae_of_all _ fun ω => ?_
  let r := timeCap (τ n ω) t
  have hr : (r:WithTop ℝ≥0) ≤ τ n ω := by unfold r;rw [cap_coe];exact min_le_right ..
  have hrT := WithTop.coe_le_coe.mp (hr.trans (ht n ω))
  have hb : 2 * B r ω ≤ n := by
    have hle := energy_real_cap H n (show τ n ≤ energyStop H n from fun _ => min_le_right ..) r ω
    change realEnergy (stopField (τ n) H) r ω ≤ n at hle
    rw [realEnergy_stopField,stoppedProcess_eq_of_le hr] at hle
    have p := (white_relative_finite hx hy ho hd he T).1
    unfold B whiteClock
    rw [min_eq_left hrT,← white_shift_energy p]
    exact hle
  change ‖L r ω ^ 2‖ ≤ |L r ω ^ 2 - 2 * B r ω| + (n:ℝ)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  linarith [le_abs_self (L r ω ^ 2 - 2 * B r ω)]

#print axioms white_local_L
end DotBias6
