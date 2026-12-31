import DotBias6.WhiteBound
import DotBias6.WhiteCutLaw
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

theorem white_stopped_laws    (hx : WhitePath W (.regularized ξ hξ A hI hB hFull) γ μ X u)
    (hy : WhitePath W (.regularized ξ hξ A hI hB hFull) γ ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d) (T : ℝ≥0)
    {k : ℝ} (hk : 1 < k) (hσ : IsStoppingTime F σ)
    (hs : σ ≤ whiteCut (ratio X Y d) T k) (n : ℕ)
    (hn : σ ≤ energyStop (whiteShiftField (whiteRelative A ξ γ X Y u v)) n) :
    let Z := ratio X Y d
    let Q := Bias.law P Z T
    let B := whiteClock A ξ γ X Y u v T
    let L := whiteLog A ξ γ d X Y u v T
    CutLaws F Q L B σ := by
  intro Z Q B L
  let R := whiteRelative A ξ γ X Y u v
  let H := whiteShiftField R
  let J := stopField σ H
  obtain ⟨j,f,heq⟩ := white_log_cut hx hy ho hd he T hk hσ hs n hn
  obtain ⟨_,hT,hZ,_⟩ := (white_localization hx hy ho hd he T).1 k hk
  have ht (ω) : σ ω ≤ ↑T := (hs ω).trans (hT ω)
  have hb : ∀ᵐ ω ∂P, ∀ r ≤ (σ ω).untopA, 1/k ≤ Z r ω ∧ Z r ω ≤ k :=
    hZ.mono fun ω H r hr => H r (hr.trans
      (WithTop.untopA_mono ((hT ω).trans_lt (WithTop.coe_lt_top T)).ne (hs ω)))
  have hp : PredictableField F R := white_relative_pred hI.measurableSet hx hy
  have p : PredictableField F H := measurable_const.mul hp
  have hbd := cut_bound W p n hσ ht hn j f hk hb heq
  obtain ⟨hm,hp',hzero,_,hc⟩ := white_ratio hx hy ho hd he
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
    simp only [L,Z,whiteLog,min_eq_left hrT,B]
  rw [e,h r hr]
  change localIntegral W j f r ω - realEnergy J r ω / 2 - B r ω =
      localIntegral W j f r ω - realEnergy J r ω
  linarith

#print axioms white_stopped_laws
end DotBias6
