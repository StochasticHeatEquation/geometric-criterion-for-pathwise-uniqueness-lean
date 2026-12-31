import Unified.CoupleFiberDriver
import Unified.CoupleFiberExist
import Unified.CoupleUnique

/-! A coupling of weak solutions on different spaces with a single
underlying noise. Different starts and coefficients are allowed. -/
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

variable [F.IsComplete P] [F.IsRightContinuous] [G.IsRightContinuous]
    {b : ℝ → ℝ → ℝ} {μ ν : FiniteMeasure ℝ}
    {Z : Paths.Process Ω} {U : Paths.Field Ω} {T : Paths.Process Δ} {B : Paths.Field Δ}

theorem Fiber.white_equations [R.IsComplete] (j : Fiber P Q R (whiteCode W) (whiteCode V) X Y)
    {b' : ℝ → ℝ → ℝ} (hz : WhiteEquation W b μ Z U) (ht : WhiteEquation V b' ν T B) :
    WhiteEquation j.commonWhite b μ (fun t z => Z t (X z)) (fun t z => U t (X z)) ∧
    WhiteEquation j.commonWhite b' ν (fun t z => T t (Y z)) (fun t z => B t (Y z)) :=
  ⟨hz.pull j.left (j.left_past F G) (fun _ => .refl _ _),
    ht.pull j.right (j.right_past F G) j.white_agree⟩

theorem Fiber.white_solutions [R.IsComplete] (j : Fiber P Q R (whiteCode W) (whiteCode V) X Y)
    {γ δ : ℝ} (hz : Gaussian.Solution W γ μ Z U) (ht : Gaussian.Solution V δ ν T B) :
    Gaussian.Solution j.commonWhite γ μ (fun t z => Z t (X z)) (fun t z => U t (X z)) ∧
    Gaussian.Solution j.commonWhite δ ν (fun t z => T t (Y z)) (fun t z => B t (Y z)) :=
  ⟨white_lift j.left (j.left_past F G) (fun _ => .refl _ _) hz,
    white_lift j.right (j.right_past F G) j.white_agree ht⟩

omit [G.IsComplete Q] [G.IsRightContinuous] [F.IsComplete P] [F.IsRightContinuous] in
theorem white_fiber (W : WhiteNoise P F) (V : WhiteNoise Q G) (hc : Core Q) :
    ∃ (Γ : Type (max u v)) (_ : MeasurableSpace Γ) (R : Measure Γ),
      IsProbabilityMeasure R ∧ R.IsComplete ∧ ∃ (X : Γ → Ω) (Y : Γ → Δ),
        Fiber P Q R (whiteCode W) (whiteCode V) X Y :=
  fiber_exists hc (measurable_whiteCode W) (measurable_whiteCode V) (whiteCode_law W V)

omit [G.IsRightContinuous] in
theorem Fiber.jump_equations [R.IsComplete] (j : Fiber P Q R (jumpCode D) (jumpCode J) X Y)
    {b' : ℝ → ℝ → ℝ} (hz : JumpEquation D b μ Z U) (ht : JumpEquation J b' ν T B) :
    JumpEquation j.commonJump b μ (fun t z => Z t (X z)) (fun t z => U t (X z)) ∧
    JumpEquation j.commonJump b' ν (fun t z => T t (Y z)) (fun t z => B t (Y z)) :=
  ⟨hz.pull j.left (j.left_past F G) (fun _ => .refl _ _),
    ht.pull j.right (j.right_past F G) j.jump_agree⟩

omit [G.IsRightContinuous] in
theorem Fiber.jump_solutions [R.IsComplete] (j : Fiber P Q R (jumpCode D) (jumpCode J) X Y)
    {γ δ : ℝ} (hz : LocalSolution D γ μ Z U) (ht : LocalSolution J δ ν T B) :
    LocalSolution j.commonJump γ μ (fun t z => Z t (X z)) (fun t z => U t (X z)) ∧
    LocalSolution j.commonJump δ ν (fun t z => T t (Y z)) (fun t z => B t (Y z)) :=
  ⟨jump_lift j.left (j.left_past F G) (fun _ => .refl _ _) hz,
    jump_lift j.right (j.right_past F G) j.jump_agree ht⟩

omit [G.IsComplete Q] [G.IsRightContinuous] [F.IsComplete P] [F.IsRightContinuous] in
theorem jump_fiber (D : MarkedPRM a P F) (J : MarkedPRM a Q G) (hc : Core Q) :
    ∃ (Γ : Type (max u v)) (_ : MeasurableSpace Γ) (R : Measure Γ),
      IsProbabilityMeasure R ∧ R.IsComplete ∧ ∃ (X : Γ → Ω) (Y : Γ → Δ),
        Fiber P Q R (jumpCode D) (jumpCode J) X Y :=
  fiber_exists hc (measurable_jumpCode D) (measurable_jumpCode J) (jumpCode_law D J)

end Unified.Couple
