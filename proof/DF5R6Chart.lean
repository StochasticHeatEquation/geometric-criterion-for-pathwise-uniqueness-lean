import DF5R6ActualBox

/-! Consume the actual L12 deterministic rigidity proof at exactly
401/402. The two inputs on the chart use the very same spectral witness. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open scoped NNReal ENNReal Topology
noncomputable section
namespace CriticalGeometry.DF5
open Unified.Local17 Unified.JointTransport SHEUnified.Group11.Fibre.DF5

universe w z r
variable {γ b ρ σ : ℝ} {Φ : FiniteMeasure ℝ → ℝ}

theorem white_rigidity (hg : 1/2 ≤ γ ∧ γ < 1)
    (spec : OneWidth (Shift.whiteKernel.{z} hg) (SHEClosed.Joint.scaling 2 γ) σ Φ)
    (box : Physical.positiveBoxes Φ) (chart : Rigidity.chartData Φ)
    (abs : AbsorbedAt.{0} .white γ chart) :
    UnitRigid.{0} .white γ σ Φ := by
  rw [← Theory15.white_universe.{0,z} hg] at spec
  exact l12_actual .white hg spec box chart abs

theorem white_uniform_rigid (hg : 1/2 ≤ γ ∧ γ < 1)
    (spec : OneWidth (Shift.whiteKernel.{z} hg) (SHEClosed.Joint.scaling 2 γ) σ Φ)
    (box : Physical.positiveBoxes Φ) (chart : Rigidity.chartData Φ)
    (abs : AbsorbedAt.{0} .white γ chart) :
    UniformRigid.{w} .white γ b σ Φ :=
  white_rigid spec.meas spec.dom
    (deterministic_from_unit (white_rigidity hg spec box chart abs))

theorem white_critical_chart (hg : 1/2 ≤ γ ∧ γ < 1)
    (ret : WhiteReturn.{r} γ ρ)
    (spec : OneWidth (Shift.whiteKernel.{z} hg) (SHEClosed.Joint.scaling 2 γ) σ Φ)
    (probeB : ProbeBounds (Shift.whiteKernel.{z} hg) (SHEClosed.Joint.scaling 2 γ) σ)
    (pos : WhitePositiveInput.{w} γ) (low : WindowLow.{w} .white γ Local20.whiteThreshold)
    (box : Physical.positiveBoxes Φ) (chart : Rigidity.chartData Φ)
    (abs : AbsorbedAt.{0} .white γ chart)
    (rate : 1 ≤ SHEClosed.Joint.scaling 2 γ + ρ) :
    ∀ μ : FiniteMeasure ℝ, μ ≠ 0 → Gaussian.PathwiseUnique.{w} γ μ :=
  white_critical_positive hg ret spec probeB pos low
    (white_rigidity hg spec box chart abs).2 rate

theorem jump_rigidity (a : Stable.Index) (hg : 1/a.val ≤ γ ∧ γ < 1)
    (spec : OneWidth (Shift.jumpKernel.{z} (b := a) hg) (SHEClosed.Joint.scaling a.val γ) σ Φ)
    (box : Physical.positiveBoxes Φ) (chart : Rigidity.chartData Φ)
    (abs : AbsorbedAt.{w} (.jump a) γ chart) :
    UnitRigid.{w} (.jump a) γ σ Φ := by
  rw [← Theory15.jump_universe.{w,z} (b := a) hg] at spec
  exact l12_actual (.jump a) hg spec box chart abs

theorem jump_uniform_rigid (a : Stable.Index) (hg : 1/a.val ≤ γ ∧ γ < 1)
    (spec : OneWidth (Shift.jumpKernel.{z} (b := a) hg) (SHEClosed.Joint.scaling a.val γ) σ Φ)
    (box : Physical.positiveBoxes Φ) (chart : Rigidity.chartData Φ)
    (abs : AbsorbedAt.{w} (.jump a) γ chart) :
    UniformRigid.{w} (.jump a) γ b σ Φ :=
  jump_rigid a spec.meas spec.dom
    (deterministic_from_unit (jump_rigidity a hg spec box chart abs))

theorem jump_critical_chart (a : Stable.Index) (hg : 1/a.val ≤ γ ∧ γ < 1)
    (ret : JumpReturn.{r} a γ ρ)
    (spec : OneWidth (Shift.jumpKernel.{z} (b := a) hg) (SHEClosed.Joint.scaling a.val γ) σ Φ)
    (probeB : ProbeBounds (Shift.jumpKernel.{z} (b := a) hg) (SHEClosed.Joint.scaling a.val γ) σ)
    (low : WindowLow.{w} (.jump a) γ (cutoff a))
    (box : Physical.positiveBoxes Φ) (chart : Rigidity.chartData Φ)
    (abs : AbsorbedAt.{w} (.jump a) γ chart)
    (rate : 1 ≤ SHEClosed.Joint.scaling a.val γ + ρ) :
    ∀ μ : FiniteMeasure ℝ, μ ≠ 0 → Stable.SameNoise.{w} a γ μ true ∧ Stable.SameNoise.{w} a γ μ false :=
  jump_critical_actual a hg ret spec probeB low
    (jump_rigidity a hg spec box chart abs).2 rate

end CriticalGeometry.DF5

#check @CriticalGeometry.DF5.white_rigidity
#print axioms CriticalGeometry.DF5.white_rigidity
#check @CriticalGeometry.DF5.white_uniform_rigid
#print axioms CriticalGeometry.DF5.white_uniform_rigid
#check @CriticalGeometry.DF5.white_critical_chart
#print axioms CriticalGeometry.DF5.white_critical_chart
#check @CriticalGeometry.DF5.jump_rigidity
#print axioms CriticalGeometry.DF5.jump_rigidity
#check @CriticalGeometry.DF5.jump_uniform_rigid
#print axioms CriticalGeometry.DF5.jump_uniform_rigid
#check @CriticalGeometry.DF5.jump_critical_chart
#print axioms CriticalGeometry.DF5.jump_critical_chart
