import Unified.Local18.CommonStops

/-! At every zero state, the anchor falls strictly below every positive
threshold. Thus the limit equals the capped first zero time, with a
common exceptional set for all anchor scales. -/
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


def zeroTime (Y : Clock.Trajectory) (T : ℝ≥0) : ℝ≥0 :=
  sInf {s | s = T ∨ Y s = 0}

omit m in
theorem shape_limit_before_zero (X : Paths.Process Ω) (u : Paths.Field Ω) (a j : ℝ)
    (T t : ℝ≥0) (ω : Ω) :
    shapeLimit X u a j T t ω ≤ zeroTime (fun s => X s ω) (min t T) := by
  refine le_csInf ⟨min t T,Or.inl rfl⟩ ?_
  rintro s (rfl | hs)
  · exact shape_limit_le ..
  rw [← WithTop.coe_le_coe,shape_limit_coe]
  refine iSup_le fun n => ?_
  unfold shapeStop
  refine (min_le_right ..).trans ((min_le_right ..).trans ((min_le_left ..).trans ?_))
  apply sInf_le
  refine ⟨s,rfl,?_⟩
  change X s ω = 0 at hs
  simp only [hs,anchor,FiniteMeasure.toMeasure_zero,integral_zero_measure]
  positivity

omit [IsProbabilityMeasure P] in
theorem common_zero_time (h : CommonStops P F X u j) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, ∀ a : ℝ, 0 < a → ∀ t : ℝ≥0,
      shapeLimit X u a j T t ω = zeroTime (fun s => X s ω) (min t T) := by
  filter_upwards [h.2] with ω hw T a ha t
  refine le_antisymm (shape_limit_before_zero ..) (csInf_le (OrderBot.bddBelow _) ?_)
  exact ((hw T).2 a ha t).2.2.2.imp_right fun hz => hz _ le_rfl

omit [IsProbabilityMeasure P] in
theorem manuscript_stops (h : CommonStops P F X u j) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, ∀ a : ℝ, 0 < a →
      Monotone (fun n : ℕ => shapeStop X u a j (n+1) T T ω) ∧
      Tendsto (fun n : ℕ => shapeStop X u a j (n+1) T T ω) atTop
        (𝓝 (zeroTime (fun s => X s ω) T : WithTop ℝ≥0)) ∧
      (zeroTime (fun s => X s ω) T = T ∨
        ∀ v ≥ zeroTime (fun s => X s ω) T, X v ω = 0) := by
  filter_upwards [h.2,common_zero_time h] with ω hw he T a ha
  obtain ⟨hm,_,ht,hz⟩ := (hw T).2 a ha T
  rw [he T a ha T,min_self] at ht hz
  exact ⟨hm,ht,hz⟩

omit [IsProbabilityMeasure P] in
theorem zero_time_stopping [F.IsComplete P] (h : CommonStops P F X u j) (T : ℝ≥0) :
    IsStoppingTime F (fun ω => (zeroTime (fun s => X s ω) T : WithTop ℝ≥0)) := by
  intro r
  apply Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) ((h.1 1 one_pos T T).2 r)
  filter_upwards [common_zero_time h] with ω he
  simp only [he T 1 one_pos T,min_self]

end Unified.Local18
