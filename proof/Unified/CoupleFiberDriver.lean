import Unified.CouplePast
import Unified.CoupleFiberObservation
import Unified.CoupleFiberTime
import Unified.CoupleFiberProjection
import Unified.CouplePair

/-! Both filtrations can be retained on the common driver. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Couple
universe u v w
variable {Ω : Type u} {Δ : Type v} {Γ : Type w} {E : Type*}
    [m : MeasurableSpace Ω] [d : MeasurableSpace Δ] [c : MeasurableSpace Γ]
    [n : MeasurableSpace E] {P : Measure Ω} {Q : Measure Δ} {R : Measure Γ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    {X : Γ → Ω} {Y : Γ → Δ} {L : Ω → E} {K : Δ → E}

open SheTheorem Stable
variable {F : Filtration ℝ≥0 m} {G : Filtration ℝ≥0 d}
    {a : Index} {W : WhiteNoise P F} {V : WhiteNoise Q G}
    {D : MarkedPRM a P F} {J : MarkedPRM a Q G} [G.IsComplete Q]

omit [IsProbabilityMeasure R] in
theorem Fiber.white_past (j : Fiber P Q R (whiteCode W) (whiteCode V) X Y) (t : ℝ≥0) :
    (whitePast V t).comap Y ≤ augment R ((F t).comap X) := by
  apply MeasurableSpace.comap_le_iff_le_map.mpr
  refine sup_le (iSup_le fun A => ?_) (MeasurableSpace.generateFrom_le ?_)
  · rintro _ ⟨S,hS,rfl⟩
    refine ⟨_,⟨_,W.past t A.val A.property hS,rfl⟩,?_⟩
    filter_upwards [j.white_agree A.val] with z hz
    simp only [Function.comp_apply,mem_preimage] at *
    rw [hz]
  · intro S hs
    refine ⟨∅,@MeasurableSet.empty _ ((F t).comap X),?_⟩
    filter_upwards [j.right.quasiMeasurePreserving.ae
      (measure_eq_zero_iff_ae_notMem.mp (show Q S = 0 from hs))] with z hz
    exact iff_of_false hz (notMem_empty _)

theorem Fiber.white_visible [F.IsComplete P]
    (j : Fiber P Q R (whiteCode W) (whiteCode V) X Y) (t : ℝ≥0) (S : Set Γ)
    (hs : MeasurableSet[j.raw F G t] S) : Visible R X (F t) S := by
  refine j.visible (measurable_whiteCode W) (G.le t) (j.white_past t) ?_ S hs
  intro T hT
  have hi := int_oneOn (P:=Q) (G.le _ _ hT)
  exact (same_projection (whiteInput_le V) (whiteCode_le V)
    (whiteCode_complete V) hi).trans (white_causal V t hi (measurable_const.indicator hT))

def Fiber.commonWhite [F.IsComplete P] [F.IsRightContinuous] [R.IsComplete]
    (j : Fiber P Q R (whiteCode W) (whiteCode V) X Y) : WhiteNoise R (j.joint F G) :=
  liftWhite W j.left (j.left_past F G) (j.indep (white_future_le W) W.future j.white_visible)

omit [IsProbabilityMeasure R] in
theorem Fiber.jump_past (j : Fiber P Q R (jumpCode D) (jumpCode J) X Y) (t : ℝ≥0) :
    (jumpPast J t).comap Y ≤ augment R ((F t).comap X) := by
  apply MeasurableSpace.comap_le_iff_le_map.mpr
  refine sup_le (iSup_le fun A => ?_) (MeasurableSpace.generateFrom_le ?_)
  · rintro _ ⟨S,hS,rfl⟩
    refine ⟨_,⟨_,D.past t A.val A.property hS,rfl⟩,?_⟩
    filter_upwards [j.jump_agree A.val] with z hz
    simp only [Function.comp_apply,mem_preimage] at *
    rw [hz]
  · intro S hs
    refine ⟨∅,@MeasurableSet.empty _ ((F t).comap X),?_⟩
    filter_upwards [j.right.quasiMeasurePreserving.ae
      (measure_eq_zero_iff_ae_notMem.mp (show Q S = 0 from hs))] with z hz
    exact iff_of_false hz (notMem_empty _)

theorem Fiber.jump_visible [F.IsComplete P]
    (j : Fiber P Q R (jumpCode D) (jumpCode J) X Y) (t : ℝ≥0) (S : Set Γ)
    (hs : MeasurableSet[j.raw F G t] S) : Visible R X (F t) S := by
  refine j.visible (measurable_jumpCode D) (G.le t) (j.jump_past t) ?_ S hs
  intro T hT
  have hi := int_oneOn (P:=Q) (G.le _ _ hT)
  exact (same_projection (jumpInput_le J) (jumpCode_le J)
    (jumpCode_complete J) hi).trans (jump_causal J t hi (measurable_const.indicator hT))

def Fiber.commonJump [F.IsComplete P] [F.IsRightContinuous] [R.IsComplete]
    (j : Fiber P Q R (jumpCode D) (jumpCode J) X Y) : MarkedPRM a R (j.joint F G) :=
  liftPRM D j.left (j.left_past F G) (j.indep (Shift.futureCounts_le D) D.future j.jump_visible)

end Unified.Couple
