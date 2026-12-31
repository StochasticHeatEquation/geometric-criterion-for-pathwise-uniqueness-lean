import DotBias6.LogUntil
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
variable {H : Theory05.Walsh.Field Ω} {σ : Ω → WithTop ℝ≥0}

omit m in
theorem cap_time_eq {w : WithTop ℝ≥0} (hw : w ≤ ↑T) : ↑w.untopA = w := by
  cases w with
  | top => exact ((WithTop.coe_lt_top T).not_ge hw).elim
  | coe _ => rfl

omit m in
theorem stop_energy_cap (H : Theory05.Walsh.Field Ω) (n : ℕ) (hσ : σ ≤ energyStop H n)
    (t : ℝ≥0) (ω : Ω) : pathEnergy (stopField σ H) t ω ≤ n := by
  refine le_trans ?_ (stopped_pathEnergy_le H n ω)
  rw [pathEnergy,← lintegral_indicator measurableSet_Ioc]
  refine lintegral_mono fun s => ?_
  by_cases hs : s ∈ Ioc (0:ℝ) t
  · rw [indicator_of_mem hs]
    apply lintegral_mono
    intro x
    change ‖(stopField σ H s.toNNReal ω x)^2‖ₑ ≤
      ‖(if 0 ≤ s then stopField (energyStop H n) H s.toNNReal ω x else 0)^2‖ₑ
    rw [if_pos hs.1.le]
    have hp : 0 < s.toNNReal := Real.toNNReal_pos.mpr hs.1
    by_cases hr : (s.toNNReal : WithTop ℝ≥0) ≤ σ ω
    · rw [stopField,stopField,if_pos ⟨hp,hr⟩,if_pos ⟨hp,hr.trans (hσ ω)⟩]
    · rw [stopField,if_neg (fun h => hr h.2)]
      simp
  · rw [indicator_of_notMem hs]; exact bot_le

omit m in
theorem energy_real_cap (H : Theory05.Walsh.Field Ω) (n : ℕ) (hσ : σ ≤ energyStop H n)
    (t : ℝ≥0) (ω : Ω) : energy (stopField σ H) t ω ≤ n := by
  simpa only [energy,ENNReal.toReal_natCast] using
    ENNReal.toReal_mono (ENNReal.natCast_ne_top n) (stop_energy_cap H n hσ t ω)

omit m in
theorem ends_stop (H : Theory05.Walsh.Field Ω) (ht : ∀ ω, σ ω ≤ ↑T) :
    Tilt.Ends (stopField σ H) T := by
  intro s hs ω y
  exact if_neg (fun h => (WithTop.coe_lt_coe.mpr hs).not_ge (h.2.trans (ht ω)))

#print axioms energy_real_cap
#print axioms ends_stop
end DotBias6
