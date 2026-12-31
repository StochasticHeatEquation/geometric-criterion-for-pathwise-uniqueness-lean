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

def whiteStage (Z : ℝ≥0 → Ω → ℝ) (H : Theory05.Walsh.Field Ω)
    (T : ℝ≥0) (n : ℕ) :=
  min (whiteCut Z T ((n:ℝ)+2)) (energyStop H n)

omit m in
theorem stage_mono (Z : ℝ≥0 → Ω → ℝ) (H : Theory05.Walsh.Field Ω) (T : ℝ≥0) :
    Monotone (whiteStage Z H T) := by
  intro n l hnl ω
  refine min_le_min (WithTop.coe_le_coe.mpr ?_) (energyStop_mono H hnl ω)
  let a : ℝ := (n:ℝ)+2
  let b : ℝ := (l:ℝ)+2
  have ha : 0 < a := by unfold a; positivity
  have hab : a ≤ b := add_le_add (Nat.cast_le.mpr hnl) le_rfl
  let r := crossAt (barrier Z a) 0 T 0 ω
  have hr : r ≤ T := Function.hittingBtwn_le ..
  apply not_lt.mp
  intro h
  obtain ⟨s,hs,hv⟩ := (Function.hittingBtwn_lt_iff hr).mp h
  have he : 0 < barrier Z b s ω := hv
  have hv' : 0 < barrier Z a s ω := he.trans_le
    (max_le_max (sub_le_sub_left hab _) (sub_le_sub_right (one_div_le_one_div_of_le ha hab) _))
  exact (lt_irrefl r) ((Function.hittingBtwn_lt_iff hr).mpr ⟨s,hs,hv'⟩)

theorem white_stages    (hx : WhitePath W (.regularized ξ hξ A hI hB hFull) γ μ X u)
    (hy : WhitePath W (.regularized ξ hξ A hI hB hFull) γ ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d) (T : ℝ≥0) :
    let Z := ratio X Y d
    let H := whiteShiftField (whiteRelative A ξ γ X Y u v)
    let σ := whiteStage Z H T
    (∀ n, IsStoppingTime F (σ n)) ∧
    (∀ n ω, σ n ω ≤ ↑T) ∧ Monotone σ ∧
    ∀ᵐ ω ∂Bias.law P Z T, ∀ᶠ n in atTop, σ n ω = ↑T := by
  intro Z H σ
  let R := whiteRelative A ξ γ X Y u v
  have hp : PredictableField F R := white_relative_pred hI.measurableSet hx hy
  have p : PredictableField F H := measurable_const.mul hp
  obtain ⟨hs,hc⟩ := white_localization hx hy ho hd he T
  have hk (n : ℕ) : 1 < (n:ℝ)+2 := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  refine ⟨fun n => (hs _ (hk n)).1.min (p.isStoppingTime_energyStop n),
    fun n ω => (min_le_left ..).trans ((hs _ (hk n)).2.1 ω),stage_mono ..,?_⟩
  filter_upwards [hc,(white_relative_finite hx hy ho hd he T).2.2] with ω hw h
  have hf : pathEnergy H T ω ≠ ∞ := (read_two p T ω).mp
    (((read_two hp T ω).mpr h).const_mul (√2))
  obtain ⟨N,hN⟩ := ENNReal.exists_nat_gt hf
  have ht : Tendsto (fun n : ℕ => (n:ℝ)+2) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually hw,eventually_ge_atTop N] with n hx hn
  have he : (T:WithTop ℝ≥0) ≤ energyStop H n ω := by
    rw [← not_lt,energyStop_lt_iff]
    rintro ⟨s,hs,hns⟩
    exact hns.not_ge ((pathEnergy_mono H ω hs.le).trans
      (hN.le.trans (Nat.cast_le.mpr hn)))
  exact (congrArg (fun r => min r (energyStop H n ω)) hx).trans (min_eq_left he)

#print axioms stage_mono
#print axioms white_stages
end DotBias6
