import DF5R9Levels
import DF5R8Low
import DF5R8Windows
import DF5R7Direct

/-! Physical local control from the eigenfunction and its levelwise extension. The local proof does not require a zoom weight bound. -/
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

open SHEUnified.Group11.Fibre.DF5

theorem white_rigid_levels (hg : 1/2 ≤ γ ∧ γ < 1)
    (e : Rigidity.Spectral (Shift.whiteKernel.{z} hg) (Physical.powerIndex 2 γ) ρ Φ)
    (levels : Rigidity.levelExtensions Φ) : UniformRigid.{w} .white γ b ρ Φ := by
  apply white_rigid e.meas e.weight
  apply deterministic_from_unit
  exact from_external (white_external_levels hg e levels)

theorem jump_rigid_levels (a : Stable.Index) (hg : 1/a.val ≤ γ ∧ γ < 1)
    (e : Rigidity.Spectral (Shift.jumpKernel.{z} (b:=a) hg) (Physical.powerIndex a.val γ) ρ Φ)
    (levels : Rigidity.levelExtensions Φ) : UniformRigid.{w} (.jump a) γ b ρ Φ := by
  apply jump_rigid a e.meas e.weight
  apply deterministic_from_unit
  exact from_external (jump_external_levels a hg e levels)

theorem white_local_levels (hg : 1/2 ≤ γ ∧ γ < 1)
    (e : Rigidity.Spectral (Shift.whiteKernel.{z} hg) (Physical.powerIndex 2 γ) ρ Φ)
    (levels : Rigidity.levelExtensions Φ) :
    UniformLocal.{w} .white γ Local20.whiteThreshold ρ Φ := by
  have ha : 1 < Driver.white.order := by norm_num [Driver.order]
  have ha' : Driver.white.order ≤ 2 := le_rfl
  have hb := Local20.threshold_pos 2 (Tail.gaussConst 1)
  have lin := white_window_linear.{w} γ
  exact uniform_local ha hg.1 hg.2 hb (white_eigen_sign hg e)
    (clock_windows ha hg.1 hg.2 hb lin)
    (off_windows ha ha' hg.1 hg.2 hb lin (white_window_low hg hb))
    (white_rigid_levels hg e levels)

theorem jump_local_levels (a : Stable.Index) (hg : 1/a.val ≤ γ ∧ γ < 1)
    (e : Rigidity.Spectral (Shift.jumpKernel.{z} (b:=a) hg) (Physical.powerIndex a.val γ) ρ Φ)
    (levels : Rigidity.levelExtensions Φ) :
    UniformLocal.{w} (.jump a) γ (cutoff a) ρ Φ := by
  have ha : 1 < (Driver.jump a).order := a.property.1
  have ha' : (Driver.jump a).order ≤ 2 := a.property.2.le
  have hb := cutoff_pos a
  have lin := jump_windows.{w} a γ
  exact uniform_local ha hg.1 hg.2 hb (jump_eigen_sign a hg e)
    (clock_windows ha hg.1 hg.2 hb lin)
    (off_windows ha ha' hg.1 hg.2 hb lin (jump_window_low a hg hb))
    (jump_rigid_levels a hg e levels)

theorem white_local_paper (hg : 1/2 ≤ γ ∧ γ < 1)
    (q : PaperWitness.{z} 2 γ K ρ Φ G) :
    UniformLocal.{w} .white γ Local20.whiteThreshold ρ Φ :=
  white_local_levels hg (l16_white q hg).1 (rigid_levels_of_paper q)

theorem jump_local_paper (a : Stable.Index) (hg : 1/a.val ≤ γ ∧ γ < 1)
    (q : PaperWitness.{z} a.val γ K ρ Φ G) :
    UniformLocal.{w} (.jump a) γ (cutoff a) ρ Φ :=
  jump_local_levels a hg (l16_jump (δ:=a) q hg).1 (rigid_levels_of_paper q)

end CriticalGeometry.DF5

#check @CriticalGeometry.DF5.white_rigid_levels
#print axioms CriticalGeometry.DF5.white_rigid_levels
#check @CriticalGeometry.DF5.jump_rigid_levels
#print axioms CriticalGeometry.DF5.jump_rigid_levels
#check @CriticalGeometry.DF5.white_local_levels
#print axioms CriticalGeometry.DF5.white_local_levels
#check @CriticalGeometry.DF5.jump_local_levels
#print axioms CriticalGeometry.DF5.jump_local_levels
#check @CriticalGeometry.DF5.white_local_paper
#print axioms CriticalGeometry.DF5.white_local_paper
#check @CriticalGeometry.DF5.jump_local_paper
#print axioms CriticalGeometry.DF5.jump_local_paper
