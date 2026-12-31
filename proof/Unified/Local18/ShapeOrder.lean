import Unified.Local18.UpperStops
import Unified.Local18.ZeroBoundary

/-! The actual lower threshold in Theory09 is strict. The previous
closed threshold gives a lower bound on its hitting time. Level zero
is never used. The two deterministic caps need not be ordered. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction

namespace Unified.Local18
local notation "FM" => FiniteMeasure ℝ
universe v

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FM} {u : Paths.Field Ω}

open Cuts
variable {Y : Clock.Trajectory} {T t : ℝ≥0} {j a : ℝ}


theorem floor_increasing (Y : Clock.Trajectory) (a : ℝ) :
    Monotone (fun n : ℕ => floorStop Y a (n+1)) := by
  intro n k h
  apply sInf_le_sInf
  rintro r ⟨s,rfl,hs⟩
  exact ⟨s,rfl,hs.trans_le (one_div_le_one_div_of_le (by positivity)
    (Nat.cast_le.mpr (Nat.succ_le_succ h)))⟩

theorem mass_increasing (Y : Clock.Trajectory) (T : ℝ≥0) :
    Monotone (Clock.massStop Y T) := by
  intro n k h
  refine le_csInf ⟨T,Or.inl rfl⟩ ?_
  rintro s (rfl | hs)
  · exact Clock.massStop_le ..
  exact csInf_le (OrderBot.bddBelow _) (Or.inr ((Nat.cast_le.mpr h).trans_lt hs))

theorem closed_before_strict (Y : Clock.Trajectory) (T : ℝ≥0) (a : ℝ) (n : ℕ) :
    (lowerCut Y T a n : WithTop ℝ≥0) ≤ min (T : WithTop ℝ≥0) (floorStop Y a (n+1)) := by
  refine le_min (WithTop.coe_le_coe.mpr (csInf_le (OrderBot.bddBelow _) (Or.inl rfl))) ?_
  apply le_sInf
  rintro r ⟨s,rfl,hs⟩
  refine WithTop.coe_le_coe.mpr (csInf_le (OrderBot.bddBelow _) (Or.inr ?_))
  simpa only [HeatStart.evolve,zero_sub,heatKernel_neg,Nat.cast_add,Nat.cast_one,anchor] using hs.le

omit m in
theorem shape_increasing (X : Paths.Process Ω) (u : Paths.Field Ω) (a j : ℝ)
    (T t : ℝ≥0) (ω : Ω) :
    Monotone (fun n : ℕ => shapeStop X u a j (n+1) T t ω) := by
  intro n k h
  have h' := Nat.succ_le_succ h
  exact min_le_min le_rfl (min_le_min (WithTop.coe_le_coe.mpr (mass_increasing _ _ h'))
    (min_le_min (floor_increasing _ _ h)
      (min_le_min (energyStop_mono _ h' ω) (energyStop_mono _ h' ω))))

omit m in
theorem shape_bound (X : Paths.Process Ω) (u : Paths.Field Ω) (a j : ℝ)
    (T t : ℝ≥0) (ω : Ω) (n : ℕ) :
    shapeStop X u a j n T t ω ≤ ((min t T : ℝ≥0) : WithTop ℝ≥0) := by
  rw [WithTop.coe_min]
  exact le_min (min_le_left ..) ((min_le_right ..).trans
    ((min_le_left ..).trans (WithTop.coe_le_coe.mpr (Clock.massStop_le ..))))

theorem shape_reduction (hu : Paths.PredictableField F.predictable u) (hj : 0 ≤ j)
    {ω : Ω} (hy : IsCadlag (fun s => X s ω))
    (hc : (∫⁻ p, Clock.power u j ω p ∂Clock.spaceTime T) < ∞)
    (hs : MemLp (fun p : ℝ × ℝ => (u p.1.toNNReal ω p.2 : ℝ)) 2 (Clock.spaceTime T)) :
    ∀ᶠ n : ℕ in atTop, ∀ a : ℝ, ∀ t : ℝ≥0,
      shapeStop X u a j (n+1) T t ω =
        min ((min t T : ℝ≥0) : WithTop ℝ≥0) (floorStop (fun s => X s ω) a (n+1)) := by
  filter_upwards [upper_stops_off hu hj hy hc hs] with n hn a t
  rw [shapeStop,hn.1,WithTop.coe_min,← min_assoc,← min_assoc,
    min_eq_left ((min_le_left ..).trans ((min_le_right ..).trans (le_min hn.2.1 hn.2.2)))]

end Unified.Local18
