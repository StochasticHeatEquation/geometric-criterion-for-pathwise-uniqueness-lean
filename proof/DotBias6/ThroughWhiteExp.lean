import DotBias6.ThroughMoment
import DotBias6.WhiteExponential
open TopologicalSpace Theory05.Walsh Theory05.Levy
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



theorem white_stopped_laws_through    (hx : WhitePath W (.regularized ξ hξ A hI hB hFull) γ μ X u)
    (hy : WhitePath W (.regularized ξ hξ A hI hB hFull) γ ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r ≤ T, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d)
    {k : ℝ} (hk : 1 < k) (hσ : IsStoppingTime F σ)
    (hs : σ ≤ whiteCut (pinAt (ratio X Y d) T) T k) (n : ℕ)
    (hn : σ ≤ energyStop (whiteShiftField (whiteRelative A ξ γ X Y u v)) n) :
    let Z := pinAt (ratio X Y d) T
    let Q := Bias.law P Z T
    let B := whiteClock A ξ γ X Y u v T
    let L := whiteLog A ξ γ d X Y u v T
    CutLaws F Q L B σ := by
  intro Z Q B L
  let R := whiteRelative A ξ γ X Y u v
  let H := whiteShiftField R
  let J := stopField σ H
  obtain ⟨j,f,heq⟩ := white_log_cut_through hx hy ho hd he hk hσ hs n hn
  obtain ⟨_,hT,hZ,_⟩ := (white_localization_through hx hy ho hd he).1 k hk
  have ht (ω) : σ ω ≤ ↑T := (hs ω).trans (hT ω)
  have hb : ∀ᵐ ω ∂P, ∀ r ≤ (σ ω).untopA, 1/k ≤ Z r ω ∧ Z r ω ≤ k :=
    hZ.mono fun ω H r hr => H r (hr.trans
      (WithTop.untopA_mono ((hT ω).trans_lt (WithTop.coe_lt_top T)).ne (hs ω)))
  have hp : PredictableField F R := white_relative_pred hI.measurableSet hx hy
  have p : PredictableField F H := measurable_const.mul hp
  have hbd := cut_bound W p n hσ ht hn j f hk hb heq
  obtain ⟨hm,hp',hzero,_,hc⟩ := white_ratio_through hx hy ho hd he
  refine cut_test_results hm hp' hzero hc hσ ht
    (hb.mono fun ω h r hr => (one_div_pos.mpr (zero_lt_one.trans hk)).trans_le (h r hr).1) hbd ?_
  filter_upwards [heq] with ω h r hr
  have hrT : r ≤ T := hr.trans (WithTop.untopA_mono (WithTop.coe_lt_top T).ne (ht ω))
  have hrσ := (WithTop.coe_le_coe.mpr hr).trans_eq (cap_time_eq (ht ω))
  have hc' : 2 * B r ω = realEnergy J r ω := by
    unfold J H B whiteClock
    rw [realEnergy_stopField,stoppedProcess_eq_of_le hrσ,min_eq_left hrT,white_shift_energy hp]
  refine ⟨h r hr,?_,hc'⟩
  have e : L r ω = log (Z r ω) - B r ω := by
    simp only [L,Z,whiteLog,pinAt,min_eq_left hrT,B]
  rw [e,h r hr]
  change localIntegral W j f r ω - realEnergy J r ω / 2 - B r ω =
      localIntegral W j f r ω - realEnergy J r ω
  linarith

theorem white_exponential_through    (hx : WhitePath W (.regularized ξ hξ A hI hB hFull) γ μ X u)
    (hy : WhitePath W (.regularized ξ hξ A hI hB hFull) γ ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r ≤ T, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d)  :
    let Z := pinAt (ratio X Y d) T
    let Q := Bias.law P Z T
    let B := whiteClock A ξ γ X Y u v T
    let L := whiteLog A ξ γ d X Y u v T
    WhiteExponential Q F L B T := by
  intro Z Q B L s t hst ht E hE
  obtain ⟨hm,hp,h0,_⟩ := white_ratio_through hx hy ho hd he
  have hQ : IsProbabilityMeasure Q := Bias.probability hm hp h0 T
  let H := whiteShiftField (whiteRelative A ξ γ X Y u v)
  let τ := whiteStage Z H T
  obtain ⟨hs,_,_,hc⟩ := white_stages_through hx hy ho hd he
  let U (n : ℕ) := stoppedProcess (negativeHalf L B) (τ n)
  have hu (n : ℕ) : Martingale (U n) F Q :=
    (white_stopped_laws_through hx hy ho hd he (k:=(n:ℝ)+2)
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


theorem white_exponential_on_window
    (hx : WhitePath W (.regularized ξ hξ A hI hB hFull) γ μ X u)
    (hy : WhitePath W (.regularized ξ hξ A hI hB hFull) γ ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r ≤ T, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d)
    :
    WhiteExponential (Bias.law P (ratio X Y d) T) F
      (whiteLog A ξ γ d X Y u v T) (whiteClock A ξ γ X Y u v T) T := by
  rw [← pinAt_law P (ratio X Y d) T]
  exact white_exponential_through hx hy ho hd he

#print axioms white_stopped_laws_through
#print axioms white_exponential_on_window
end DotBias6
