import DF5R7Sign

/-! Physical local estimates from the actual spectral eigenfunction
and the fixed-control inputs. No wide-scale transport estimate is needed
for this part, even for nonnegativity of the conditional deficit. -/
open MeasureTheory Set Filter Unified SheTheorem ProbabilityTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace CriticalGeometry.DF5
open SHEClosed.Actual.Regularity
open Unified.Local17 Unified.JointTransport SHEUnified.Group11.Fibre.DF5
set_option maxRecDepth 1600
set_option maxHeartbeats 950000

universe w z r
variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {μ : FiniteMeasure ℝ} {X Y : Paths.Process Ω}
    {u v : Paths.Field Ω} {α γ k h s ρ σ : ℝ} {Φ : FiniteMeasure ℝ → ℝ}
    {E R : ℕ → ℝ → ℝ → Ω → ℝ}


variable {b : ℝ}
theorem white_rigid_eigen (hg : 1/2 ≤ γ ∧ γ < 1)
    (e : Rigidity.Spectral (Shift.whiteKernel.{z} hg) (Physical.powerIndex 2 γ) ρ Φ)
    (chart : Rigidity.chartData Φ) (abs : AbsorbedAt.{0} .white γ chart) :
    UniformRigid.{w} .white γ b ρ Φ := by
  apply white_rigid e.meas e.weight
  apply deterministic_from_unit
  apply from_external
  rw [← Theory15.white_universe.{0,z} hg] at e
  intro L hl
  exact Rigidity.rigid_actual_box (i:=none) hg e chart hl
    (by norm_num : (401/402:ℝ) ∈ Ioo (0:ℝ) 1) (abs L hl)

theorem jump_rigid_eigen (a : Stable.Index) (hg : 1/a.val ≤ γ ∧ γ < 1)
    (e : Rigidity.Spectral (Shift.jumpKernel.{z} (b:=a) hg) (Physical.powerIndex a.val γ) ρ Φ)
    (chart : Rigidity.chartData Φ) (abs : AbsorbedAt.{w} (.jump a) γ chart) :
    UniformRigid.{w} (.jump a) γ b ρ Φ := by
  apply jump_rigid a e.meas e.weight
  apply deterministic_from_unit
  apply from_external
  rw [← Theory15.jump_universe.{w,z} (b:=a) hg] at e
  intro L hl
  exact Rigidity.rigid_actual_box (i:=some a) hg e chart hl
    (by norm_num : (401/402:ℝ) ∈ Ioo (0:ℝ) 1) (abs L hl)

theorem white_local_eigen (hg : 1/2 ≤ γ ∧ γ < 1)
    (e : Rigidity.Spectral (Shift.whiteKernel.{z} hg) (Physical.powerIndex 2 γ) ρ Φ)
    (chart : Rigidity.chartData Φ) (abs : AbsorbedAt.{0} .white γ chart)
    (pos : WhitePositiveInput.{w} γ) (low : WindowLow.{w} .white γ Local20.whiteThreshold) :
    UniformLocal.{w} .white γ Local20.whiteThreshold ρ Φ := by
  have ha : 1 < Driver.white.order := by norm_num [Driver.order]
  have ha' : Driver.white.order ≤ 2 := le_rfl
  have hb := Local20.threshold_pos 2 (Tail.gaussConst 1)
  have lin := white_windows (white_data pos)
  exact uniform_local ha hg.1 hg.2 hb (white_eigen_sign hg e)
    (clock_windows ha hg.1 hg.2 hb lin) (off_windows ha ha' hg.1 hg.2 hb lin low)
    (white_rigid_eigen hg e chart abs)

theorem jump_local_eigen (a : Stable.Index) (hg : 1/a.val ≤ γ ∧ γ < 1)
    (e : Rigidity.Spectral (Shift.jumpKernel.{z} (b:=a) hg) (Physical.powerIndex a.val γ) ρ Φ)
    (chart : Rigidity.chartData Φ) (abs : AbsorbedAt.{w} (.jump a) γ chart)
    (low : WindowLow.{w} (.jump a) γ (cutoff a)) :
    UniformLocal.{w} (.jump a) γ (cutoff a) ρ Φ := by
  have ha : 1 < (Driver.jump a).order := a.property.1
  have ha' : (Driver.jump a).order ≤ 2 := a.property.2.le
  have hb := cutoff_pos a
  have lin := jump_windows.{w} a γ
  exact uniform_local ha hg.1 hg.2 hb (jump_eigen_sign a hg e)
    (clock_windows ha hg.1 hg.2 hb lin) (off_windows ha ha' hg.1 hg.2 hb lin low)
    (jump_rigid_eigen a hg e chart abs)

end CriticalGeometry.DF5

#check @CriticalGeometry.DF5.white_rigid_eigen
#print axioms CriticalGeometry.DF5.white_rigid_eigen
#check @CriticalGeometry.DF5.jump_rigid_eigen
#print axioms CriticalGeometry.DF5.jump_rigid_eigen
#check @CriticalGeometry.DF5.white_local_eigen
#print axioms CriticalGeometry.DF5.white_local_eigen
#check @CriticalGeometry.DF5.jump_local_eigen
#print axioms CriticalGeometry.DF5.jump_local_eigen
