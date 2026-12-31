import Unified.CoupleEquation
import Unified.CoupleSeparation

/-! Apply pathwise uniqueness, when available, to a relative self-joining. -/
universe v w
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Couple

variable {Ω : Type v} {Δ : Type*} {H N U : MeasurableSpace Ω} [m : MeasurableSpace Ω] [d : MeasurableSpace Δ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Δ} [IsProbabilityMeasure Q]
    {X Y : Δ → Ω}

open SheTheorem Stable
variable {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} {W : WhiteNoise P F} {D : MarkedPRM a P F}
    {γ : ℝ} {μ : FiniteMeasure ℝ} {Z : Paths.Process Ω} {u : Paths.Field Ω}

variable {b : ℝ → ℝ → ℝ}

def WhiteUnique (b : ℝ → ℝ → ℝ) (μ : FiniteMeasure ℝ) : Prop :=
  ∀ {T : Type v} [d : MeasurableSpace T] {M : Measure T} [IsProbabilityMeasure M]
    {G : Filtration ℝ≥0 d} [G.IsRightContinuous] [G.IsComplete M] (V : WhiteNoise M G)
    {A B : Paths.Process T} {x y : Paths.Field T},
    WhiteEquation V b μ A x → WhiteEquation V b μ B y → ∀ᵐ z ∂M, ∀ t, A t z = B t z

theorem white_unique_power (ha : 1/(2:ℝ) ≤ γ ∧ γ < 1) (hn : μ ≠ 0) :
    Gaussian.PathwiseUnique.{v} γ μ ↔ WhiteUnique.{v} (powerCoeff γ) μ := by
  constructor
  · intro h T d M hp G hr hc V A B x y hA hB
    exact h V (white_power.mpr ⟨ha,hn,hA⟩) (white_power.mpr ⟨ha,hn,hB⟩)
  intro h T d M hp G hr hc V A B x y hA hB
  exact h V (white_power.mp hA).2.2 (white_power.mp hB).2.2

theorem WhiteEquation.same {T : Type w} [d : MeasurableSpace T] {M : Measure T}
    [IsProbabilityMeasure M] [M.IsComplete] {f g : T → Ω}
    (h : WhiteEquation W b μ Z u) (hu : WhiteUnique.{w} b μ)
    (j : Joining P (whiteInput W) M f g) :
    ∀ᵐ z ∂M, ∀ t, Z t (f z) = Z t (g z) :=
  hu (sharedWhite W j)
    (h.pull j.left (j.left_past F) (fun _ => .refl _ _))
    (h.pull j.right (j.right_past F) (fun A => j.agree (whiteInput_value W A)))

def JumpUnique (a : Index) (b : ℝ → ℝ → ℝ) (μ : FiniteMeasure ℝ) : Prop :=
  ∀ {T : Type v} [d : MeasurableSpace T] {M : Measure T} [IsProbabilityMeasure M]
    {G : Filtration ℝ≥0 d} [G.IsRightContinuous] [G.IsComplete M] (V : MarkedPRM a M G)
    {A B : Paths.Process T} {x y : Paths.Field T},
    JumpEquation V b μ A x → JumpEquation V b μ B y → ∀ᵐ z ∂M, ∀ t, A t z = B t z

theorem jump_unique_power (ha : 1/a.val ≤ γ ∧ γ < 1) (hn : μ ≠ 0) :
    JumpPathwiseUnique.{v} a γ μ ↔ JumpUnique.{v} a (powerCoeff γ) μ := by
  constructor
  · intro h T d M hp G hr hc V A B x y hA hB
    exact h V (jump_power.mpr ⟨ha,hn,hA⟩) (jump_power.mpr ⟨ha,hn,hB⟩)
  intro h T d M hp G hr hc V A B x y hA hB
  exact h V (jump_power.mp hA).2.2 (jump_power.mp hB).2.2

theorem JumpEquation.same {T : Type w} [d : MeasurableSpace T] {M : Measure T}
    [IsProbabilityMeasure M] [M.IsComplete] {f g : T → Ω}
    (h : JumpEquation D b μ Z u) (hu : JumpUnique.{w} a b μ)
    (j : Joining P (jumpInput D) M f g) :
    ∀ᵐ z ∂M, ∀ t, Z t (f z) = Z t (g z) :=
  hu (sharedJump D j)
    (h.pull j.left (j.left_past F) (fun _ => .refl _ _))
    (h.pull j.right (j.right_past F) (fun A => j.agree_nat (jumpInput_count D A)))

end Unified.Couple
