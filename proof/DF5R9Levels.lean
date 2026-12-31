import DF5R9Probe
import RigidClosure.PaperRigidity
import DF5R6ActualBox

/-! The global extension in PaperWitness restricts to the exact level predicates of L12 R8. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open scoped NNReal ENNReal Topology
noncomputable section
namespace CriticalGeometry.DF5
open Unified.Local17 Unified.Local19 Unified.JointTransport
open Unified.QuantZoom
open SHEUnified.Group12 (PaperWitness)
open SHEClosed.Actual.Regularity
set_option maxRecDepth 1900
set_option maxHeartbeats 1700000
universe w z r
variable {K : Physical.Law} {α γ ρ σ k b : ℝ}
    {Φ : FiniteMeasure ℝ → ℝ} {G : Measure ℝ → ℝ}

theorem rigid_levels_of_paper (q : PaperWitness.{z} α γ K ρ Φ G) :
    Rigidity.levelExtensions Φ := by
  obtain ⟨_,_,_,_,_,_,agree,levels,_⟩ := q
  intro L _
  refine ⟨G,fun μ _ => agree μ,?_⟩
  intro s μ fin fm lev lm cv
  exact levels L (fun n => ⟨s n,fin n,lev n⟩) ⟨μ,fm,lm⟩ cv

theorem white_external_levels (hg : 1/2 ≤ γ ∧ γ < 1)
    (e : Rigidity.Spectral (Shift.whiteKernel.{z} hg) (Physical.powerIndex 2 γ) ρ Φ)
    (levels : Rigidity.levelExtensions Φ) :
    ExternalRigid.{w} .white γ ρ Φ := by
  rw [← Theory15.white_universe.{w,z} hg] at e
  intro L hl
  exact Rigidity.rigid_of_actual_levels (i:=none) hg e.rho e.meas e.weight e.box
    e.eigen levels hl (by norm_num : (401/402:ℝ) ∈ Ioo (0:ℝ) 1)

theorem jump_external_levels (a : Stable.Index) (hg : 1/a.val ≤ γ ∧ γ < 1)
    (e : Rigidity.Spectral (Shift.jumpKernel.{z} (b:=a) hg) (Physical.powerIndex a.val γ) ρ Φ)
    (levels : Rigidity.levelExtensions Φ) :
    ExternalRigid.{w} (.jump a) γ ρ Φ := by
  rw [← Theory15.jump_universe.{w,z} (b:=a) hg] at e
  intro L hl
  exact Rigidity.rigid_of_actual_levels (i:=some a) hg e.rho e.meas e.weight e.box
    e.eigen levels hl (by norm_num : (401/402:ℝ) ∈ Ioo (0:ℝ) 1)

theorem white_external_paper (hg : 1/2 ≤ γ ∧ γ < 1)
    (q : PaperWitness.{z} 2 γ K ρ Φ G) : ExternalRigid.{w} .white γ ρ Φ :=
  white_external_levels hg (l16_white q hg).1 (rigid_levels_of_paper q)

theorem jump_external_paper (a : Stable.Index) (hg : 1/a.val ≤ γ ∧ γ < 1)
    (q : PaperWitness.{z} a.val γ K ρ Φ G) : ExternalRigid.{w} (.jump a) γ ρ Φ :=
  jump_external_levels a hg (l16_jump (δ:=a) q hg).1 (rigid_levels_of_paper q)

end CriticalGeometry.DF5

#check @CriticalGeometry.DF5.rigid_levels_of_paper
#print axioms CriticalGeometry.DF5.rigid_levels_of_paper
#check @CriticalGeometry.DF5.white_external_levels
#print axioms CriticalGeometry.DF5.white_external_levels
#check @CriticalGeometry.DF5.jump_external_levels
#print axioms CriticalGeometry.DF5.jump_external_levels
#check @CriticalGeometry.DF5.white_external_paper
#print axioms CriticalGeometry.DF5.white_external_paper
#check @CriticalGeometry.DF5.jump_external_paper
#print axioms CriticalGeometry.DF5.jump_external_paper
