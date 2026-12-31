import Unified.TailInterface
import Unified.RegularWhiteStop
import Unified.RegularJumpStop

/-! The accumulated α-clock is the energy of a predictable scalar
control on (r,1]. Clip it at N and at 1 - 1/N, allowing an empty window. -/
open MeasureTheory ProbabilityTheory SheTheorem Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local17.Backward

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} {r : ℝ≥0} {a q : ℝ} {H : ℝ≥0 → Ω → ℝ → ℝ}
    {M : ℝ≥0 → Ω → ℝ}

def gauge (a : ℝ) (H : ℝ≥0 → Ω → ℝ → ℝ) (s : ℝ≥0) (w : Ω) (y : ℝ) :=
  ‖H s w y‖ ^ (a/2)

def control (a : ℝ) (r : ℝ≥0) (H : ℝ≥0 → Ω → ℝ → ℝ) :=
  timeWindow r 1 (gauge a H)

theorem control_pred (h : PredictableField F H) (a : ℝ) (r : ℝ≥0) :
    PredictableField F (control a r H) :=
  by
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    exact PredictableField.timeWindow (H:=gauge a H) ((Measurable.norm h).pow_const _) r 1

omit m in
theorem gauge_sq (ha : 0 < a) (H : ℝ≥0 → Ω → ℝ → ℝ) (t : ℝ≥0) (w : Ω) (y : ℝ) :
    ‖gauge a H t w y‖ₑ ^ (2:ℕ) = ‖H t w y‖ₑ ^ a := by
  rw [gauge,Real.eNorm_of_nonneg (by positivity),← ENNReal.ofReal_rpow_of_nonneg
    (norm_nonneg _) (by positivity),ofReal_norm,← ENNReal.rpow_mul_natCast]
  norm_num

omit m in
theorem energy_eq (ha : 0 < a) (r : ℝ≥0) (H : ℝ≥0 → Ω → ℝ → ℝ) (t : ℝ≥0) (w : Ω) :
    pathEnergy (control a r H) t w = Tail.clock a r (min t 1) H w := by
  rw [← Tail.scalar_energy]
  change Tail.energy (Tail.window r 1 (gauge a H)) t w = _
  rw [Tail.energy_window_eq]
  simp only [Tail.windowEnergy,Tail.clock,gauge_sq ha]

def cutoff (n : ℕ) : ℝ≥0 := if n = 0 then 0 else (1 - 1/(n:ℝ)).toNNReal

theorem cutoff_le (n : ℕ) : cutoff n ≤ 1 := by
  unfold cutoff
  split
  · exact zero_le_one
  · rw [Real.toNNReal_le_iff_le_coe,NNReal.coe_one]
    exact sub_le_self _ (by positivity)

def cap (a : ℝ) (r : ℝ≥0) (H : ℝ≥0 → Ω → ℝ → ℝ) (n : ℕ) (w : Ω) : ℝ≥0 :=
  (min (energyStop (control a r H) n w) (↑(cutoff n) : WithTop ℝ≥0)).untop
    (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right ..))

omit m in
theorem cap_coe (a : ℝ) (r : ℝ≥0) (H : ℝ≥0 → Ω → ℝ → ℝ) (n : ℕ) (w : Ω) :
    (↑(cap a r H n w) : WithTop ℝ≥0) = min (energyStop (control a r H) n w) ↑(cutoff n) :=
  WithTop.coe_untop _ _

theorem cap_stop [F.IsRightContinuous] (h : PredictableField F H) (a : ℝ) (r : ℝ≥0) (n : ℕ) :
    IsStoppingTime F (fun w => (cap a r H n w : WithTop ℝ≥0)) := by
  simp_rw [cap_coe]
  exact ((control_pred h a r).isStoppingTime_energyStop n).min_const _

omit m in
theorem cap_le (a : ℝ) (r : ℝ≥0) (H : ℝ≥0 → Ω → ℝ → ℝ) (n : ℕ) (w : Ω) :
    cap a r H n w ≤ cutoff n := by
  rw [← WithTop.coe_le_coe,cap_coe]
  exact min_le_right ..

def stopped (a : ℝ) (r : ℝ≥0) (H : ℝ≥0 → Ω → ℝ → ℝ) (n : ℕ) :=
  stopField (fun w => (cap a r H n w : WithTop ℝ≥0)) H

def budget (a : ℝ) (r : ℝ≥0) (H : ℝ≥0 → Ω → ℝ → ℝ) (n : ℕ) :=
  Tail.clock a r 1 (stopped a r H n)

omit m in
theorem budget_eq (ha : 0 < a) (r : ℝ≥0) (H : ℝ≥0 → Ω → ℝ → ℝ) (n : ℕ) (w : Ω) :
    budget a r H n w = Tail.clock a r (cap a r H n w) H w := by
  have hc : (cap a r H n w : ℝ) ≤ (↑(1:ℝ≥0) : ℝ) :=
    NNReal.coe_le_coe.mpr ((cap_le ..).trans (cutoff_le _))
  have hr := NNReal.coe_nonneg r
  unfold budget Tail.clock
  rw [← lintegral_indicator measurableSet_Ioc,← lintegral_indicator measurableSet_Ioc]
  apply lintegral_congr
  intro s
  simp only [indicator,mem_Ioc,stopped,stopField,Real.toNNReal_pos,WithTop.coe_le_coe,
    Real.toNNReal_le_iff_le_coe]
  split_ifs <;> first | rfl | (solve | simp [ENNReal.zero_rpow_of_pos ha]) | grind

omit m in
theorem budget_empty (ha : 0 < a) {n : ℕ} (hn : cutoff n ≤ r) (H : ℝ≥0 → Ω → ℝ → ℝ) (w : Ω) :
    budget a r H n w = 0 := by
  rw [budget_eq ha,Tail.clock,Ioc_eq_empty_of_le (NNReal.coe_le_coe.mpr ((cap_le ..).trans hn))]
  simp

omit m in
theorem budget_le (ha : 0 < a) (r : ℝ≥0) (H : ℝ≥0 → Ω → ℝ → ℝ) (n : ℕ) (w : Ω) :
    budget a r H n w ≤ n := by
  rw [budget_eq ha,← min_eq_left ((cap_le a r H n w).trans (cutoff_le n)),← energy_eq ha]
  have h : (↑(cap a r H n w) : WithTop ℝ≥0) ≤ energyStop (control a r H) n w := by
    rw [cap_coe]; exact min_le_left ..
  refine le_trans ?_ (stopped_pathEnergy_le (control a r H) n w)
  rw [pathEnergy,← lintegral_indicator measurableSet_Ioc]
  apply lintegral_mono
  intro s
  by_cases hs : s ∈ Ioc (0:ℝ) (cap a r H n w : ℝ)
  case neg => rw [indicator_of_notMem hs]; exact bot_le
  rw [indicator_of_mem hs]
  have e : (↑s.toNNReal : WithTop ℝ≥0) ≤ energyStop (control a r H) n w :=
    le_trans (WithTop.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr hs.2)) h
  simp only [spatialEnergy,zeroExtendField,ite_eq_left hs.1.le,stopField,
    ite_eq_left (And.intro (Real.toNNReal_pos.mpr hs.1) e),le_refl]

end Unified.Local17.Backward

#check Unified.Local17.Backward.gauge
#print axioms Unified.Local17.Backward.gauge
#check Unified.Local17.Backward.control
#print axioms Unified.Local17.Backward.control
#check Unified.Local17.Backward.control_pred
#print axioms Unified.Local17.Backward.control_pred
#check Unified.Local17.Backward.gauge_sq
#print axioms Unified.Local17.Backward.gauge_sq
#check Unified.Local17.Backward.energy_eq
#print axioms Unified.Local17.Backward.energy_eq
#check Unified.Local17.Backward.cutoff
#print axioms Unified.Local17.Backward.cutoff
#check Unified.Local17.Backward.cutoff_le
#print axioms Unified.Local17.Backward.cutoff_le
#check Unified.Local17.Backward.cap
#print axioms Unified.Local17.Backward.cap
#check Unified.Local17.Backward.cap_coe
#print axioms Unified.Local17.Backward.cap_coe
#check Unified.Local17.Backward.cap_stop
#print axioms Unified.Local17.Backward.cap_stop
#check Unified.Local17.Backward.cap_le
#print axioms Unified.Local17.Backward.cap_le
#check Unified.Local17.Backward.stopped
#print axioms Unified.Local17.Backward.stopped
#check Unified.Local17.Backward.budget
#print axioms Unified.Local17.Backward.budget
#check Unified.Local17.Backward.budget_eq
#print axioms Unified.Local17.Backward.budget_eq
#check Unified.Local17.Backward.budget_empty
#print axioms Unified.Local17.Backward.budget_empty
#check Unified.Local17.Backward.budget_le
#print axioms Unified.Local17.Backward.budget_le
