import Unified.Local17.PoleCenter
import Unified.Local17.ZeroDriver

/-! Deterministic-time heat projection under the original filtration.
The terminal time is a+d. Its residual variance is r, with no upper
bound on any of the three time parameters. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped Topology ENNReal NNReal

noncomputable section
namespace Unified.Local17.Physical
open Poles

universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {γ b d : ℝ} {μ : FM} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {W : WhiteNoise P F} {a : Stable.Index} {D : Stable.MarkedPRM a P F}

def heatProjection (P : Measure Ω) (F : Filtration ℝ≥0 m) (X : Paths.Process Ω) : Prop :=
  ∀ a d r z : ℝ, 0 ≤ a → 0 < d → 0 < r →
    let f := fun w => HeatStart.evolve (X (a+d).toNNReal w) r z
    Integrable f P ∧ P[f | F a.toNNReal] =ᵐ[P] fun w =>
      HeatStart.evolve (X a.toNNReal w) (d+r) z

omit [F.IsRightContinuous] [F.IsComplete P] [IsProbabilityMeasure P] in
theorem projection_of_poles
    (pole : ∀ S : ℝ≥0, 0 < S → ∀ r : ℝ, 0 < r → ∀ z : ℝ,
      ∃ M : ℝ≥0 → Ω → ℝ, Martingale M F P ∧
        ∀ t : ℝ≥0, t ≤ S → ∀ᵐ ω ∂P, HeatStart.evolve (X t ω) ((S:ℝ)+r-t) z = M t ω) :
    heatProjection P F X := by
  intro a d r z ha hd hr
  let S := (a+d).toNNReal
  have ht : 0 < a+d := by linarith
  have hs : 0 < S := Real.toNNReal_pos.mpr ht
  have le : a.toNNReal ≤ S := Real.toNNReal_mono (by linarith)
  obtain ⟨M,hm,eq⟩ := pole S hs r hr z
  have et := eq S le_rfl
  have ea := eq a.toNNReal le
  rw [show (S:ℝ)+r-S=r by ring] at et
  have time : (S:ℝ)+r-(a.toNNReal:ℝ) = d+r := by
    rw [show (S:ℝ)=a+d from Real.coe_toNNReal _ ht.le,Real.coe_toNNReal _ ha]
    ring
  rw [time] at ea
  have e : (fun w => HeatStart.evolve (X S w) r z) =ᵐ[P] M S := et
  have f : (fun w => HeatStart.evolve (X a.toNNReal w) (d+r) z) =ᵐ[P] M a.toNNReal := ea
  exact ⟨(hm.integrable S).congr e.symm,
    (condExp_congr_ae e).trans ((hm.condExp_ae_eq le).trans f.symm)⟩

theorem white_projection (sol : Gaussian.Solution W γ μ X u) : heatProjection P F X :=
  projection_of_poles fun _ ht _ hr z => white_backward_pole sol ht hr z

theorem jump_projection (sol : Stable.LocalSolution D γ μ X u) : heatProjection P F X :=
  projection_of_poles fun _ ht _ hr z => jump_backward_pole sol ht hr z

theorem white_actual (sol : Gaussian.Solution W γ μ X u) :
    let K := Shift.whiteKernel.{v} sol.admissible
    atStart.{v} K 2 μ ∧ unitState K μ ∧ ∀ t, K t 0 = Measure.dirac 0 := by
  exact ⟨⟨Ω,m,P,F,X,u,inferInstance,sol.paths,Shift.white_from_state (Shift.white_start_iff.mp sol).2,
    white_projection sol⟩,white_unit sol (white_centered sol),Absorb.whiteStateZero W _⟩

theorem jump_actual (sol : Stable.LocalSolution D γ μ X u) :
    let K := Shift.jumpKernel.{v} (b:=a) sol.admissible
    atStart.{v} K a.val μ ∧ unitState K μ ∧ ∀ t, K t 0 = Measure.dirac 0 := by
  exact ⟨⟨Ω,m,P,F,X,u,inferInstance,sol.paths,Shift.jump_from_state (Shift.jump_start_iff.mp sol).2,
    jump_projection sol⟩,jump_unit sol (jump_centered sol),Absorb.jumpStateZero D _⟩

end Unified.Local17.Physical

#check Unified.Local17.Physical.heatProjection
#print axioms Unified.Local17.Physical.heatProjection
#check Unified.Local17.Physical.projection_of_poles
#print axioms Unified.Local17.Physical.projection_of_poles
#check Unified.Local17.Physical.white_projection
#print axioms Unified.Local17.Physical.white_projection
#check Unified.Local17.Physical.jump_projection
#print axioms Unified.Local17.Physical.jump_projection
#check Unified.Local17.Physical.white_actual
#print axioms Unified.Local17.Physical.white_actual
#check Unified.Local17.Physical.jump_actual
#print axioms Unified.Local17.Physical.jump_actual
