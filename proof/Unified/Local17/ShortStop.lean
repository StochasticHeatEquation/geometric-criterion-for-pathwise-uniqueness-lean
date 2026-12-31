import Unified.Local17.ShortHolder
import Unified.Local17.BackwardStop
import Unified.Local17.PinActualLocal
import Unified.Local17.PinWeightedStops

open MeasureTheory Set Filter SheTheorem Unified ProbabilityTheory
open scoped ENNReal NNReal Topology
noncomputable section
namespace Unified.Local17.Short

open Backward (gauge gauge_sq)
variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} {r : ℝ≥0} {a q : ℝ} {H : ℝ≥0 → Ω → ℝ → ℝ}
    {M : ℝ≥0 → Ω → ℝ}

def control (a : ℝ) (r T : ℝ≥0) (H : ℝ≥0 → Ω → ℝ → ℝ) :=
  timeWindow r T (gauge a H)

theorem control_pred (h : PredictableField F H) (a : ℝ) (r T : ℝ≥0) :
    PredictableField F (control a r T H) :=
  by
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    exact PredictableField.timeWindow (H:=gauge a H) ((Measurable.norm h).pow_const _) r T

omit m in
theorem energy_eq (ha : 0 < a) (r T : ℝ≥0) (H : ℝ≥0 → Ω → ℝ → ℝ) (t : ℝ≥0) (w : Ω) :
    pathEnergy (control a r T H) t w = Tail.clock a r (min t T) H w := by
  rw [← Tail.scalar_energy]
  change Tail.energy (Tail.window r T (gauge a H)) t w = _
  rw [Tail.energy_window_eq]
  simp only [Tail.windowEnergy,Tail.clock,gauge_sq ha]

def cap (a : ℝ) (r T : ℝ≥0) (H : ℝ≥0 → Ω → ℝ → ℝ) (n : ℕ) (w : Ω) : ℝ≥0 :=
  (min (energyStop (control a r T H) n w) (↑T : WithTop ℝ≥0)).untop
    (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right ..))

omit m in
theorem cap_coe (a : ℝ) (r T : ℝ≥0) (H : ℝ≥0 → Ω → ℝ → ℝ) (n : ℕ) (w : Ω) :
    (↑(cap a r T H n w) : WithTop ℝ≥0) = min (energyStop (control a r T H) n w) ↑T :=
  WithTop.coe_untop _ _

theorem cap_stop [F.IsRightContinuous] (h : PredictableField F H) (a : ℝ) (r T : ℝ≥0) (n : ℕ) :
    IsStoppingTime F (fun w => (cap a r T H n w : WithTop ℝ≥0)) := by
  simp_rw [cap_coe]
  exact ((control_pred h a r T).isStoppingTime_energyStop n).min_const _

omit m in
theorem cap_le (a : ℝ) (r T : ℝ≥0) (H : ℝ≥0 → Ω → ℝ → ℝ) (n : ℕ) (w : Ω) :
    cap a r T H n w ≤ T := by
  rw [← WithTop.coe_le_coe,cap_coe]
  exact min_le_right ..

def stopped (a : ℝ) (r T : ℝ≥0) (H : ℝ≥0 → Ω → ℝ → ℝ) (n : ℕ) :=
  stopField (fun w => (cap a r T H n w : WithTop ℝ≥0)) H

def budget (a : ℝ) (r T : ℝ≥0) (H : ℝ≥0 → Ω → ℝ → ℝ) (n : ℕ) :=
  Tail.clock a r T (stopped a r T H n)

omit m in
theorem budget_eq (ha : 0 < a) (r T : ℝ≥0) (H : ℝ≥0 → Ω → ℝ → ℝ) (n : ℕ) (w : Ω) :
    budget a r T H n w = Tail.clock a r (cap a r T H n w) H w := by
  have hc : (cap a r T H n w : ℝ) ≤ (T : ℝ) :=
    NNReal.coe_le_coe.mpr (cap_le ..)
  have hr := NNReal.coe_nonneg r
  unfold budget Tail.clock
  rw [← lintegral_indicator measurableSet_Ioc,← lintegral_indicator measurableSet_Ioc]
  apply lintegral_congr
  intro s
  simp only [indicator,mem_Ioc,stopped,stopField,Real.toNNReal_pos,WithTop.coe_le_coe,
    Real.toNNReal_le_iff_le_coe]
  split_ifs <;> first | rfl | (solve | simp [ENNReal.zero_rpow_of_pos ha]) | grind

omit m in
theorem budget_le (ha : 0 < a) (r T : ℝ≥0) (H : ℝ≥0 → Ω → ℝ → ℝ) (n : ℕ) (w : Ω) :
    budget a r T H n w ≤ n := by
  rw [budget_eq ha,← min_eq_left (cap_le a r T H n w),← energy_eq ha]
  have h : (↑(cap a r T H n w) : WithTop ℝ≥0) ≤ energyStop (control a r T H) n w := by
    rw [cap_coe]; exact min_le_left ..
  refine le_trans ?_ (stopped_pathEnergy_le (control a r T H) n w)
  rw [pathEnergy,← lintegral_indicator measurableSet_Ioc]
  apply lintegral_mono
  intro s
  by_cases hs : s ∈ Ioc (0:ℝ) (cap a r T H n w : ℝ)
  case neg => rw [indicator_of_notMem hs]; exact bot_le
  rw [indicator_of_mem hs]
  have e : (↑s.toNNReal : WithTop ℝ≥0) ≤ energyStop (control a r T H) n w :=
    le_trans (WithTop.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr hs.2)) h
  simp only [spatialEnergy,zeroExtendField,ite_eq_left hs.1.le,stopField,
    ite_eq_left (And.intro (Real.toNNReal_pos.mpr hs.1) e),le_refl]


omit m in
theorem exhaust (ha : 0 < a) {T : ℝ≥0} {w : Ω} (hf : Tail.clock a r T H w ≠ ∞) :
    ∀ᶠ n : ℕ in atTop, budget a r T H n w = Tail.clock a r T H w := by
  obtain ⟨k,hk⟩ := ENNReal.exists_nat_gt hf
  filter_upwards [eventually_ge_atTop k] with n hn
  have hh : (T : WithTop ℝ≥0) ≤ energyStop (control a r T H) n w := by
    by_contra! he
    obtain ⟨t,ht,he'⟩ := (energyStop_lt_iff (H:=control a r T H) n w T).mp he
    have hb := he'.trans_le (pathEnergy_mono _ w ht.le)
    change (n:ℝ≥0∞) < pathEnergy (control a r T H) T w at hb
    rw [energy_eq ha,min_self] at hb
    exact hb.not_ge (hk.le.trans (Nat.cast_le.mpr hn))
  have he : cap a r T H n w = T := WithTop.coe_injective (by rw [cap_coe,min_eq_right hh])
  rw [budget_eq ha,he]

end Unified.Local17.Short

#check Unified.Local17.Short.control
#print axioms Unified.Local17.Short.control
#check Unified.Local17.Short.control_pred
#print axioms Unified.Local17.Short.control_pred
#check Unified.Local17.Short.energy_eq
#print axioms Unified.Local17.Short.energy_eq
#check Unified.Local17.Short.cap
#print axioms Unified.Local17.Short.cap
#check Unified.Local17.Short.cap_coe
#print axioms Unified.Local17.Short.cap_coe
#check Unified.Local17.Short.cap_stop
#print axioms Unified.Local17.Short.cap_stop
#check Unified.Local17.Short.cap_le
#print axioms Unified.Local17.Short.cap_le
#check Unified.Local17.Short.stopped
#print axioms Unified.Local17.Short.stopped
#check Unified.Local17.Short.budget
#print axioms Unified.Local17.Short.budget
#check Unified.Local17.Short.budget_eq
#print axioms Unified.Local17.Short.budget_eq
#check Unified.Local17.Short.budget_le
#print axioms Unified.Local17.Short.budget_le
#check Unified.Local17.Short.exhaust
#print axioms Unified.Local17.Short.exhaust
