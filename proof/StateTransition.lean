import AdjacentMoments
import Unified.ResolveSemigroup

/- Use the universal state kernels on the universe of the original driver.
At a nonzero deterministic start an existence witness suffices to identify
the output. There is no assertion of joint uniqueness of coupled solutions. -/
open MeasureTheory Set Filter Unified SheTheorem ProbabilityTheory Unified.Stable
  SHEClosed.Actual SHEClosed.Joint
open scoped Topology NNReal ENNReal
namespace CriticalGeometry
local notation "FM" => FiniteMeasure ℝ
universe v w

noncomputable def whiteExistence (γ : ℝ) : Prop :=
  ∀ μ : FM, μ ≠ 0 →
    ∃ (S : Type v) (_ : MeasurableSpace S) (Q : Measure S) (_ : IsProbabilityMeasure Q)
      (G : Filtration ℝ≥0 (inferInstance : MeasurableSpace S)) (_ : G.IsRightContinuous)
      (_ : G.IsComplete Q) (W : WhiteNoise Q G) (Y : Paths.Process S) (u : Paths.Field S),
      Gaussian.Solution W γ μ Y u

noncomputable def jumpExistence (a : Index) (γ : ℝ) : Prop :=
  ∀ μ : FM, μ ≠ 0 →
    ∃ (S : Type v) (_ : MeasurableSpace S) (Q : Measure S) (_ : IsProbabilityMeasure Q)
      (G : Filtration ℝ≥0 (inferInstance : MeasurableSpace S)) (_ : G.IsRightContinuous)
      (_ : G.IsComplete Q) (D : MarkedPRM a Q G) (Y : Paths.Process S) (u : Paths.Field S),
      LocalSolution D γ μ Y u

variable {γ T M q : ℝ} {a δ : Index}

theorem whiteResolvedOutput (g : 1/2 ≤ γ ∧ γ < 1)
    (ex : whiteExistence.{v} γ) (t : ℝ≥0)
    (zero : Shift.whiteKernel.{v} g t 0 = Measure.dirac 0) :
    whiteOutput.{v} γ t (Shift.whiteKernel.{v} g t) := by
  intro ν
  by_cases h : ν = 0
  · exact .inl ⟨h,h.symm ▸ zero⟩
  obtain ⟨S,m,Q,p,G,r,c,W,Y,u,s⟩ := ex ν h
  exact .inr ⟨S,m,Q,p,G,r,c,W,Y,u,s.weakSolution,
    Shift.white_from_state (Shift.white_start_iff.mp s).2 t⟩

theorem jumpResolvedOutput (g : 1/a.val ≤ γ ∧ γ < 1)
    (ex : jumpExistence.{v} a γ) (t : ℝ≥0)
    (zero : Shift.jumpKernel.{v} (b:=a) g t 0 = Measure.dirac 0) :
    jumpOutput.{v} a γ t (Shift.jumpKernel.{v} (b:=a) g t) := by
  intro ν
  by_cases h : ν = 0
  · exact .inl ⟨h,h.symm ▸ zero⟩
  obtain ⟨S,m,Q,p,G,r,c,D,Y,u,s⟩ := ex ν h
  exact .inr ⟨S,m,Q,p,G,r,c,D,Y,u,s.weakSolution,
    Shift.jump_from_state (Shift.jump_start_iff.mp s).2 t⟩

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {W : WhiteNoise P F} {B : MarkedPRM a P F} {μ : FM}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {Φ : FM → ℝ}

theorem resolvedWhiteSplice (sol : Gaussian.Solution W γ μ X u)
    (mΦ : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (ap : ∀ h : ℝ, 0 < h → h ≤ T/2 →
      stageApproximation.{w} δ (fun _ => Limit.atomic δ) 2 γ (h/2).toNNReal
        (Shift.whiteKernel.{v} sol.admissible (h/2).toNNReal))
    (sq : ∀ h : ℝ, 0 < h → h ≤ T/2 →
      kernelSquare (Shift.whiteKernel.{v} sol.admissible (h/2).toNNReal) Φ (scaling 2 γ) h M) :
    spliceInput P F Φ X (scaling 2 γ) T := by
  apply whiteSplice (δ:=δ) (M:=M) sol mΦ dom
  exact fun h hh ht => ⟨_,inferInstance,Shift.white_marginal sol.admissible _ Ω,
    ap h hh ht,sq h hh ht⟩

theorem resolvedJumpSplice (sol : LocalSolution B γ μ X u)
    (mΦ : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (ap : ∀ h : ℝ, 0 < h → h ≤ T/2 →
      stageApproximation.{w} a (fun _ => Limit.truncated a) a.val γ (h/2).toNNReal
        (Shift.jumpKernel.{v} (b:=a) sol.admissible (h/2).toNNReal))
    (sq : ∀ h : ℝ, 0 < h → h ≤ T/2 →
      kernelSquare (Shift.jumpKernel.{v} (b:=a) sol.admissible (h/2).toNNReal)
        Φ (scaling a.val γ) h M) :
    spliceInput P F Φ X (scaling a.val γ) T := by
  apply jumpSplice (M:=M) sol mΦ dom
  exact fun h hh ht => ⟨_,inferInstance,Shift.jump_marginal (b:=a) sol.admissible _ Ω,
    ap h hh ht,sq h hh ht⟩

end CriticalGeometry
