import DotBias6.WhiteRatioIntegral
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

theorem white_exponential    (hx : WhitePath W (.regularized ξ hξ A hI hB hFull) γ μ X u)
    (hy : WhitePath W (.regularized ξ hξ A hI hB hFull) γ ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d) (T : ℝ≥0) :
    let Z := ratio X Y d
    let Q := Bias.law P Z T
    let B := whiteClock A ξ γ X Y u v T
    let L := whiteLog A ξ γ d X Y u v T
    WhiteExponential Q F L B T := by
  intro Z Q B L s t hst ht E hE
  obtain ⟨hm,hp,h0,_⟩ := white_ratio hx hy ho hd he
  have hQ : IsProbabilityMeasure Q := Bias.probability hm hp h0 T
  let H := whiteShiftField (whiteRelative A ξ γ X Y u v)
  let τ := whiteStage Z H T
  obtain ⟨hs,_,_,hc⟩ := white_stages hx hy ho hd he T
  let U (n : ℕ) := stoppedProcess (negativeHalf L B) (τ n)
  have hu (n : ℕ) : Martingale (U n) F Q :=
    (white_stopped_laws hx hy ho hd he T (k:=(n:ℝ)+2)
      (by linarith [Nat.cast_nonneg (α:=ℝ) n]) (hs n)
      (fun _ => min_le_left ..) n (fun _ => min_le_right ..)).2.2
  let R n ω := ENNReal.ofReal (U n t ω / U n s ω)
  have hr (n) : Measurable (R n) :=
    (((hu n).1 t).measurable.mono (F.le t) le_rfl |>.div
      (((hu n).1 s).measurable.mono (F.le s) le_rfl)).ennreal_ofReal
  have he' (n) : (∫⁻ ω in E, R n ω ∂Q) = Q E :=
    ratio_lintegral (hu n) (fun _ _ => Real.exp_pos _) hst hE
  have hlim : Tendsto (fun n => ∫⁻ ω in E, R n ω ∂Q) atTop (𝓝 (Q E)) :=
    tendsto_const_nhds.congr fun n => (he' n).symm
  refine le_trans ?_ ((lintegral_liminf_le (μ:=Q.restrict E) (u:=atTop) hr).trans_eq hlim.liminf_eq)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_of_ae hc] with ω hw
  apply le_of_eq
  symm
  apply Tendsto.liminf_eq
  apply tendsto_const_nhds.congr'
  filter_upwards [hw] with n hn
  have hg : (t:WithTop ℝ≥0) ≤ τ n ω := (WithTop.coe_le_coe.mpr ht).trans_eq hn.symm
  unfold R U
  rw [stoppedProcess_eq_of_le hg,stoppedProcess_eq_of_le ((WithTop.coe_le_coe.mpr hst).trans hg)]
  unfold negativeHalf
  rw [← Real.exp_sub]
  congr 2
  ring

theorem white_tail    (hx : WhitePath W (.regularized ξ hξ A hI hB hFull) γ μ X u)
    (hy : WhitePath W (.regularized ξ hξ A hI hB hFull) γ ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d) (T : ℝ≥0) :
    WhiteTail (Bias.law P (ratio X Y d) T) F
      (whiteLog A ξ γ d X Y u v T) (whiteClock A ξ γ X Y u v T) T :=
  white_tail_conditional hx hy ho hd he T (white_exponential hx hy ho hd he T)

#print axioms white_exponential
#print axioms white_tail
end DotBias6
