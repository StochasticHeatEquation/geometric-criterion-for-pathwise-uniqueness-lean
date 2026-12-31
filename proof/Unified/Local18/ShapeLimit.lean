import Unified.Local18.ShapeOrder

/-! The supremum is a finite stopping time on the original filtration.
Before the deterministic cap, an early limit forces all the closed
lower cuts to have occurred by that limit. -/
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


def shapeLimit (X : Paths.Process Ω) (u : Paths.Field Ω) (a j : ℝ)
    (T t : ℝ≥0) (ω : Ω) : ℝ≥0 :=
  (⨆ n : ℕ, shapeStop X u a j (n+1) T t ω).untop
    ((iSup_le fun n => shape_bound X u a j T t ω (n+1)).trans_lt
      (WithTop.coe_lt_top _)).ne

omit m in
theorem shape_limit_coe (X : Paths.Process Ω) (u : Paths.Field Ω) (a j : ℝ)
    (T t : ℝ≥0) (ω : Ω) :
    (shapeLimit X u a j T t ω : WithTop ℝ≥0) = ⨆ n : ℕ, shapeStop X u a j (n+1) T t ω :=
  WithTop.coe_untop _ _

omit m in
theorem shape_limit_le (X : Paths.Process Ω) (u : Paths.Field Ω) (a j : ℝ)
    (T t : ℝ≥0) (ω : Ω) : shapeLimit X u a j T t ω ≤ min t T := by
  rw [← WithTop.coe_le_coe,shape_limit_coe]
  exact iSup_le fun n => shape_bound X u a j T t ω (n+1)

omit m in
theorem shape_tendsto (X : Paths.Process Ω) (u : Paths.Field Ω) (a j : ℝ)
    (T t : ℝ≥0) (ω : Ω) :
    Tendsto (fun n : ℕ => shapeStop X u a j (n+1) T t ω) atTop
      (𝓝 (shapeLimit X u a j T t ω : WithTop ℝ≥0)) := by
  rw [shape_limit_coe]
  exact tendsto_atTop_iSup (shape_increasing X u a j T t ω)

omit [IsProbabilityMeasure P] in
theorem shape_limit_time [F.IsComplete P] [F.IsRightContinuous] {α : ℝ}
    (h : Paths.PathData P F α μ X u) (ha : 0 < a) (j : ℝ) (T t : ℝ≥0) :
    IsStoppingTime F (fun ω => (shapeLimit X u a j T t ω : WithTop ℝ≥0)) := by
  intro s
  simp only [shape_limit_coe,iSup_le_iff,ofPred_forall]
  exact MeasurableSet.iInter fun n => shapeStop_time h ha j (n+1) T t s

omit m in
theorem lower_before_limit {ω : Ω}
    (red : ∀ᶠ n : ℕ in atTop, ∀ a : ℝ, ∀ t : ℝ≥0,
      shapeStop X u a j (n+1) T t ω =
        min ((min t T : ℝ≥0) : WithTop ℝ≥0) (floorStop (fun s => X s ω) a (n+1)))
    (a : ℝ) (t : ℝ≥0) (n : ℕ) :
    lowerCut (fun s => X s ω) (min t T) a n ≤ shapeLimit X u a j T t ω := by
  obtain ⟨k,hk,hn⟩ := (red.and (eventually_ge_atTop n)).exists
  rw [← WithTop.coe_le_coe,shape_limit_coe]
  refine le_trans ?_ (le_iSup (fun i : ℕ => shapeStop X u a j (i+1) T t ω) k)
  rw [hk a t]
  exact (closed_before_strict _ _ _ _).trans (min_le_min le_rfl (floor_increasing _ _ hn))

end Unified.Local18
