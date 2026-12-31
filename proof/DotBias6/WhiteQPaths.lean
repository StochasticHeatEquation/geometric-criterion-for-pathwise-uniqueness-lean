import DotBias6.WhiteExponential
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

theorem white_Q_paths    (hx : WhitePath W (.regularized ξ hξ A hI hB hFull) γ μ X u)
    (hy : WhitePath W (.regularized ξ hξ A hI hB hFull) γ ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d) (T : ℝ≥0) :
    let Z := ratio X Y d
    let Q := Bias.law P Z T
    let B := whiteClock A ξ γ X Y u v T
    let L := whiteLog A ξ γ d X Y u v T
    IsStronglyPredictable F (fun r ω => 2 * B r ω) ∧
    (∀ᵐ ω ∂Q, L 0 ω = 0 ∧ Continuous (fun r => L r ω) ∧
      B 0 ω = 0 ∧ Monotone (fun r => B r ω) ∧ Continuous (fun r => B r ω)) := by
  intro Z Q B L
  let R := whiteRelative A ξ γ X Y u v
  let H := whiteShiftField R
  let τ := fun _ : Ω => (T:WithTop ℝ≥0)
  have hs : IsStoppingTime F τ := isStoppingTime_const F T
  obtain ⟨hp,_,hf⟩ := white_relative_finite hx hy ho hd he T
  have p : PredictableField F H := measurable_const.mul hp
  have ht (t) : timeCap (T:WithTop ℝ≥0) t = min t T := by
    apply WithTop.coe_injective
    rw [cap_coe,WithTop.coe_min]
  have hc : B = realEnergy (stopField τ R) := by
    rw [realEnergy_stopField]
    funext t ω
    change realEnergy R (min t T) ω = realEnergy R (timeCap (T:WithTop ℝ≥0) t) ω
    rw [ht]
  have hb : (fun t ω => 2 * B t ω) = realEnergy (stopField τ H) := by
    rw [realEnergy_stopField]
    funext t ω
    change 2 * realEnergy R (min t T) ω = realEnergy H (timeCap (T:WithTop ℝ≥0) t) ω
    rw [ht,white_shift_energy hp]
  have hl : LocallySquareIntegrable Q (stopField τ R) := by
    intro t
    rw [pathEnergy_stopField]
    filter_upwards [hf] with ω h
    exact ne_top_of_le_ne_top h (pathEnergy_mono R ω (show timeCap (T:WithTop ℝ≥0) t ≤ T by
      rw [ht];exact min_le_right ..))
  obtain ⟨hm,hn,h0,hd',hx'⟩ := white_ratio hx hy ho hd he
  have hac : Q ≪ P := withDensity_absolutelyContinuous _ _
  refine ⟨hb.symm ▸ (p.stopField hs).predictable_realEnergy,?_⟩
  have hr : ∀ᵐ ω ∂Q, Monotone (fun r => B r ω) ∧ Continuous (fun r => B r ω) := by
    rw [hc]
    exact (realEnergy_regular (hp.stopField hs) hl).mono fun ω h => h.2
  have hz : B 0 = 0 := hc.symm ▸ realEnergy_zero _
  filter_upwards [hr,h0.filter_mono hac.ae_le,hx'.filter_mono hac.ae_le,
    Bias.positive hm hn hd' h0 T] with ω h hZ hX hpos
  obtain ⟨b,hb,hb'⟩ := hpos
  have hh : Continuous (fun t => Z (min t T) ω) := hX.comp (continuous_id.min continuous_const)
  have hz' : B 0 ω = 0 := congrFun hz ω
  refine ⟨?_,(hh.log (fun r => (hb.trans_le (hb' _ (min_le_right r T)).1).ne')).sub h.2,
    hz',h⟩
  change log (ratio X Y d (min 0 T) ω) - B 0 ω = 0
  rw [min_eq_left (show (0:ℝ≥0) ≤ T from bot_le),hZ,hz',log_one,sub_zero]

#print axioms white_Q_paths
end DotBias6
