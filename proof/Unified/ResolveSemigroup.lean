import Unified.ResolveMarginal

/-! Two-step consistency after any finite stop on any past event.
Pointwise Chapman–Kolmogorov is also proved at each deterministic
state for which an actual solution is given. -/
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped Topology ENNReal NNReal
noncomputable section
namespace Unified.Shift
open Resolve Stable
universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {τ : Ω → ℝ≥0} {B : Set Ω}

omit [IsProbabilityMeasure P] in
theorem Transition.twice {K : ℝ≥0 → Kernel State State}
    (h : ∀ t, Transition P F X t (K t))
    (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))
    (hB : MeasurableSet[hτ.measurableSpace] B) (s t : ℝ≥0) :
    ((P.restrict B).map (state τ X)).bind (K (s+t)) =
      (((P.restrict B).map (state τ X)).bind (K s)).bind (K t) := by
  have hm := hτ.measurableSpace_mono (stopping hτ s) (fun _ =>
    WithTop.coe_le_coe.mpr le_self_add) _ hB
  rw [← h (s+t) hτ B hB, ← h s hτ B hB]
  have he := h t (τ:=fun ω => τ ω+s) (stopping hτ s) B hm
  have eq : path τ X (s+t) = path (fun ω => τ ω+s) X t := by
    funext ω
    change X (τ ω+(s+t)) ω = X (τ ω+s+t) ω
    rw [add_assoc]
  rw [eq]
  exact he

variable [F.IsComplete P] [F.IsRightContinuous]
    {u : Paths.Field Ω} {ξ : Ω → State} {γ : ℝ} {b : Index}
    {W : WhiteNoise P F} {N : MarkedPRM b P F} {μ : State}

theorem white_from_state (h : WhiteStart W γ (fun _ => μ) X u) (t : ℝ≥0) :
    P.map (X t) = whiteKernel.{v} h.1.admissible t μ := by
  rw [white_marginal h.1.admissible t Ω h]
  simp [Measure.dirac_bind (whiteKernel.{v} h.1.admissible t).measurable]

theorem jump_from_state (h : JumpStart N γ (fun _ => μ) X u) (t : ℝ≥0) :
    P.map (X t) = jumpKernel.{v} (b:=b) h.1.admissible t μ := by
  rw [jump_marginal (b:=b) h.1.admissible t Ω h]
  simp [Measure.dirac_bind (jumpKernel.{v} (b:=b) h.1.admissible t).measurable]

theorem white_chapman (h : WhiteStart W γ (fun _ => μ) X u) (s t : ℝ≥0) :
    whiteKernel.{v} h.1.admissible (s+t) μ =
      (whiteKernel.{v} h.1.admissible s μ).bind (whiteKernel.{v} h.1.admissible t) := by
  rw [← white_from_state h,← white_from_state h]
  exact white_marginal h.1.admissible t Ω (h.restart
    (τ:=fun _ => s) (isStoppingTime_const _ _))

theorem jump_chapman (h : JumpStart N γ (fun _ => μ) X u) (s t : ℝ≥0) :
    jumpKernel.{v} (b:=b) h.1.admissible (s+t) μ =
      (jumpKernel.{v} (b:=b) h.1.admissible s μ).bind
        (jumpKernel.{v} (b:=b) h.1.admissible t) := by
  rw [← jump_from_state h,← jump_from_state h]
  exact jump_marginal (b:=b) h.1.admissible t Ω (h.restart
    (τ:=fun _ => s) (isStoppingTime_const _ _))

end Unified.Shift
