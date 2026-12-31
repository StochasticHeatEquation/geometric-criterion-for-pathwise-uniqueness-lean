import Unified.Local17.WeakRealization

/-! The original equation, density at each fixed positive time, marginals,
transitions and backward heat projections refer to the same process.
The origin may carry an atom. -/
open MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local17.Physical
open SHEClosed.Actual.Regularity

universe v
variable {a : Stable.Index} {γ : ℝ} {μ : FM}
    {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {W : WhiteNoise P F} {D : Stable.MarkedPRM a P F}
    {X : Paths.Process Ω} {u : Paths.Field Ω}

def realizedHeat (K : Law) (α : ℝ) (μ : FM) (P : Measure Ω)
    (F : Filtration ℝ≥0 m) (X : Paths.Process Ω) (u : Paths.Field Ω) : Prop :=
  Paths.PathData P F α μ X u ∧ (∀ t, P.map (X t) = K t μ) ∧
    (∀ t, Shift.Transition P F X t (K t)) ∧ heatProjection P F X

theorem white_weak_heat (hμ : μ ≠ 0) (sol : Gaussian.WeakSolution W γ μ X u) :
    realizedHeat (Shift.whiteKernel.{v} sol.admissible) 2 μ P F X u := by
  have s := (gaussian_iff hμ).mpr sol
  exact ⟨s.paths,Shift.white_from_state (Shift.white_start_iff.mp s).2,
    Shift.white_transition s,white_projection s⟩

theorem jump_weak_heat (hμ : μ ≠ 0) (sol : Stable.LocalWeakSolution D γ μ X u) :
    realizedHeat (Shift.jumpKernel.{v} (b:=a) sol.admissible) a.val μ P F X u := by
  have s := (stable_iff hμ).mpr sol
  exact ⟨s.paths,Shift.jump_from_state (Shift.jump_start_iff.mp s).2,
    Shift.jump_transition s,jump_projection s⟩

theorem white_heat_start (hg : 1/2 ≤ γ ∧ γ < 1) (hμ : μ ≠ 0) :
    ∃ (S : Type v) (_ : MeasurableSpace S) (Q : Measure S) (_ : IsProbabilityMeasure Q)
      (G : Filtration ℝ≥0 (inferInstance : MeasurableSpace S)) (_ : G.IsRightContinuous)
      (_ : G.IsComplete Q) (B : WhiteNoise Q G) (Y : Paths.Process S) (w : Paths.Field S),
      Gaussian.Solution B γ μ Y w ∧ realizedHeat (Shift.whiteKernel.{v} hg) 2 μ Q G Y w := by
  obtain ⟨S,m,Q,p,G,r,c,B,Y,w,s⟩ := white_exists_all.{v} hg μ hμ
  exact ⟨S,m,Q,p,G,r,c,B,Y,w,s,white_weak_heat hμ s.weakSolution⟩

theorem jump_heat_start (hg : 1/a.val ≤ γ ∧ γ < 1) (hμ : μ ≠ 0) :
    ∃ (S : Type v) (_ : MeasurableSpace S) (Q : Measure S) (_ : IsProbabilityMeasure Q)
      (G : Filtration ℝ≥0 (inferInstance : MeasurableSpace S)) (_ : G.IsRightContinuous)
      (_ : G.IsComplete Q) (B : Stable.MarkedPRM a Q G) (Y : Paths.Process S) (w : Paths.Field S),
      Stable.LocalSolution B γ μ Y w ∧
        realizedHeat (Shift.jumpKernel.{v} (b:=a) hg) a.val μ Q G Y w := by
  obtain ⟨S,m,Q,p,G,r,c,B,Y,w,s⟩ := jump_exists_all.{v} hg μ hμ
  exact ⟨S,m,Q,p,G,r,c,B,Y,w,s,jump_weak_heat hμ s.weakSolution⟩

end Unified.Local17.Physical

#check Unified.Local17.Physical.realizedHeat
#print axioms Unified.Local17.Physical.realizedHeat
#check Unified.Local17.Physical.white_weak_heat
#print axioms Unified.Local17.Physical.white_weak_heat
#check Unified.Local17.Physical.jump_weak_heat
#print axioms Unified.Local17.Physical.jump_weak_heat
#check Unified.Local17.Physical.white_heat_start
#print axioms Unified.Local17.Physical.white_heat_start
#check Unified.Local17.Physical.jump_heat_start
#print axioms Unified.Local17.Physical.jump_heat_start
