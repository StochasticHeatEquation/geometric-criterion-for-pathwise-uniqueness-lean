import L16R5.DF5Physical
import DF5Restart

/-! Physical critical direction with the two restart issues exposed
    separately.  Start with DF5Weighted for the independent comparison.
    No auxiliary uniqueness principle appears as a hypothesis. -/
open MeasureTheory Set Filter Unified SheTheorem ProbabilityTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace CriticalGeometry.DF5

set_option maxHeartbeats 1200000


universe w z r v
variable {γ b ρ σ : ℝ} {Φ : FiniteMeasure ℝ → ℝ}

theorem white_laws (hg : 1/2 ≤ γ ∧ γ < 1)
    (spec : OneWidth (Shift.whiteKernel.{z} hg) (SHEClosed.Joint.scaling 2 γ) σ Φ)
    (hb : 0 < b) (lin : WindowLinear.{w} .white γ b) (low : WindowLow.{w} .white γ b)
    (seq : RigiditySequence.{v} .white γ σ Φ)
    (capture : PairRestart.{v,w} .white γ b σ Φ) :
    UniformLocal.{w} .white γ b σ Φ := by
  rw [← Theory15.white_universe.{w,z} hg] at spec
  exact white_uniform hg spec hb lin low
    (restart_rigidity (white_sign hg spec) seq capture)

theorem jump_laws (a : Stable.Index) (hg : 1/a.val ≤ γ ∧ γ < 1)
    (spec : OneWidth (Shift.jumpKernel.{z} (b := a) hg) (SHEClosed.Joint.scaling a.val γ) σ Φ)
    (low : WindowLow.{w} (.jump a) γ (cutoff a))
    (seq : RigiditySequence.{v} (.jump a) γ σ Φ)
    (capture : PairRestart.{v,w} (.jump a) γ (cutoff a) σ Φ) :
    UniformLocal.{w} (.jump a) γ (cutoff a) σ Φ := by
  rw [← Theory15.jump_universe.{w,z} (b := a) hg] at spec
  exact jump_uniform a hg spec low (restart_rigidity (jump_sign a hg spec) seq capture)

theorem white_from_sequence (hg : 1/2 ≤ γ ∧ γ < 1) (ret : WhiteReturn.{r} γ ρ)
    (spec : OneWidth (Shift.whiteKernel.{z} hg) (SHEClosed.Joint.scaling 2 γ) σ Φ)
    (probeB : ProbeBounds (Shift.whiteKernel.{z} hg) (SHEClosed.Joint.scaling 2 γ) σ)
    (hb : 0 < b) (lin : WindowLinear.{w} .white γ b) (low : WindowLow.{w} .white γ b)
    (seq : RigiditySequence.{v} .white γ σ Φ)
    (capture : PairRestart.{v,w} .white γ b σ Φ)
    (rate : 1 ≤ SHEClosed.Joint.scaling 2 γ + ρ) :
    ∀ μ : FiniteMeasure ℝ, μ ≠ 0 → Gaussian.PathwiseUnique.{w} γ μ := by
  rw [white_return_identification hg ret probeB] at rate
  have out := white_laws hg spec hb lin low seq capture
  intro μ hμ S mS Q iQ G rc cp W A B f g hx hy
  exact (white_integrated hμ hx.weakSolution hy.weakSolution hg spec out).unique rate

theorem jump_from_sequence (a : Stable.Index) (hg : 1/a.val ≤ γ ∧ γ < 1)
    (ret : JumpReturn.{r} a γ ρ)
    (spec : OneWidth (Shift.jumpKernel.{z} (b := a) hg) (SHEClosed.Joint.scaling a.val γ) σ Φ)
    (probeB : ProbeBounds (Shift.jumpKernel.{z} (b := a) hg) (SHEClosed.Joint.scaling a.val γ) σ)
    (low : WindowLow.{w} (.jump a) γ (cutoff a))
    (seq : RigiditySequence.{v} (.jump a) γ σ Φ)
    (capture : PairRestart.{v,w} (.jump a) γ (cutoff a) σ Φ)
    (rate : 1 ≤ SHEClosed.Joint.scaling a.val γ + ρ) :
    ∀ μ : FiniteMeasure ℝ, μ ≠ 0 →
      Stable.SameNoise.{w} a γ μ true ∧ Stable.SameNoise.{w} a γ μ false := by
  rw [jump_return_identification a hg ret probeB] at rate
  have out := jump_laws a hg spec low seq capture
  intro μ hμ
  suffices z : Stable.SameNoise.{w} a γ μ true from ⟨z,(Stable.sameNoise_iff a γ μ).mp z⟩
  intro S mS Q iQ G rc cp D A B f g hx hy
  simp only [ite_true] at hx hy
  exact (jump_integrated hμ hx.weakSolution hy.weakSolution hg spec out).unique rate

end CriticalGeometry.DF5

#check @CriticalGeometry.DF5.white_laws
#print axioms CriticalGeometry.DF5.white_laws
#check @CriticalGeometry.DF5.jump_laws
#print axioms CriticalGeometry.DF5.jump_laws
#check @CriticalGeometry.DF5.white_from_sequence
#print axioms CriticalGeometry.DF5.white_from_sequence
#check @CriticalGeometry.DF5.jump_from_sequence
#print axioms CriticalGeometry.DF5.jump_from_sequence

#check @CriticalGeometry.DF5.point
#print axioms CriticalGeometry.DF5.point
#check @CriticalGeometry.DF5.probe
#print axioms CriticalGeometry.DF5.probe
#check @CriticalGeometry.DF5.cutoff
#print axioms CriticalGeometry.DF5.cutoff
#check @CriticalGeometry.DF5.D₀
#print axioms CriticalGeometry.DF5.D₀
#check @CriticalGeometry.DF5.widenFactor
#print axioms CriticalGeometry.DF5.widenFactor
#check @CriticalGeometry.DF5.Driver
#print axioms CriticalGeometry.DF5.Driver
#check @CriticalGeometry.DF5.Driver.order
#print axioms CriticalGeometry.DF5.Driver.order
#check @CriticalGeometry.DF5.Reading
#print axioms CriticalGeometry.DF5.Reading
#check @CriticalGeometry.DF5.Reading.cost
#print axioms CriticalGeometry.DF5.Reading.cost
#check @CriticalGeometry.DF5.Reading.inside
#print axioms CriticalGeometry.DF5.Reading.inside
