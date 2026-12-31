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

def liftStop (T : ℝ≥0) (σ : Ω → WithTop ℝ≥0) (ω : Ω) :=
  if σ ω < ↑T then σ ω else ⊤

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem lift_time (T : ℝ≥0) (hσ : IsStoppingTime F σ) :
    IsStoppingTime F (liftStop T σ) := by
  intro r
  rcases lt_or_ge r T with h|h
  · have e : {ω | liftStop T σ ω ≤ ↑r} = {ω | σ ω ≤ ↑r} := by
      ext ω
      simp only [mem_setOf_eq,liftStop]
      split_ifs with g
      · rfl
      · exact iff_of_false (WithTop.coe_lt_top r).not_ge
          (fun he => g (he.trans_lt (WithTop.coe_lt_coe.mpr h)))
    rw [e]
    exact hσ r
  · have e : {ω | liftStop T σ ω ≤ ↑r} = {ω | σ ω < ↑T} := by
      ext ω
      simp only [mem_setOf_eq,liftStop]
      split_ifs with g
      · exact iff_of_true (g.le.trans (WithTop.coe_le_coe.mpr h)) g
      · exact iff_of_false (WithTop.coe_lt_top r).not_ge g
    rw [e]
    exact hσ.measurableSet_lt_le h

omit m in
theorem lift_stop_eq {V : ℝ≥0 → Ω → ℝ} (hv : ∀ t, V t = V (min t T))
    (ht : ∀ ω, σ ω ≤ ↑T) :
    stoppedProcess V (liftStop T σ) = stoppedProcess V σ := by
  funext t ω
  rcases lt_or_eq_of_le (ht ω) with h|h
  · simp only [stoppedProcess,liftStop,if_pos h]
  · rw [stoppedProcess_eq_of_le (show (t:WithTop ℝ≥0) ≤ liftStop T σ ω by
      simp only [liftStop,h,lt_self_iff_false,if_false,le_top])]
    rw [hv t]
    change V (min t T) ω = V (timeCap (σ ω) t) ω
    congr 2
    apply WithTop.coe_injective
    rw [cap_coe,h,WithTop.coe_min]

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem lift_local {Q : Measure Ω} {ρ : ℕ → Ω → WithTop ℝ≥0}
    (hs : ∀ n, IsStoppingTime F (ρ n)) (hm : Monotone ρ)
    (hc : ∀ᵐ ω ∂Q, ∀ᶠ n in atTop, ρ n ω = ↑T) :
    IsLocalizingSequence F (fun n => liftStop T (ρ n)) Q where
  isStoppingTime n := lift_time T (hs n)
  mono := ae_of_all _ fun ω i j hij => by
    have h := hm hij ω
    change liftStop T (ρ i) ω ≤ liftStop T (ρ j) ω
    unfold liftStop
    by_cases hj : ρ j ω < (T:WithTop ℝ≥0)
    · rw [if_pos hj,if_pos (h.trans_lt hj)];exact h
    · rw [if_neg hj]; exact le_top
  tendsto_top := hc.mono fun ω hw => tendsto_const_nhds.congr' (by
    filter_upwards [hw] with n hn
    simp only [liftStop,hn,lt_self_iff_false,if_false])

#print axioms lift_local
end DotBias6
