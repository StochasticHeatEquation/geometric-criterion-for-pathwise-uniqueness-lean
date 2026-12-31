import DF5Continuous
import L16R5.DF5Critical

/-! Direct route from the uniform estimate to the original common-driver
    pairs. The weak formulation is upgraded on the given probability space.
    No new coupling, filtration or versions of the two processes are chosen. -/
open MeasureTheory Set Filter Unified SheTheorem ProbabilityTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace CriticalGeometry.DF5

set_option maxHeartbeats 160000


open SHEClosed.Actual.Regularity
universe w z r
variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {μ : FiniteMeasure ℝ} {X Y : Paths.Process Ω}
    {u v : Paths.Field Ω} {α γ k h s ρ : ℝ}

variable {b σ : ℝ} {Φ : FiniteMeasure ℝ → ℝ}

section
variable [F.IsRightContinuous] [F.IsComplete P]

theorem white_integrated {W : WhiteNoise P F} (hμ : μ ≠ 0)
    (hx : Gaussian.WeakSolution W γ μ X u) (hy : Gaussian.WeakSolution W γ μ Y v)
    (hg : 1/2 ≤ γ ∧ γ < 1)
    (spec : OneWidth (Shift.whiteKernel.{z} hg) (SHEClosed.Joint.scaling 2 γ) σ Φ)
    (out : UniformLocal.{w} .white γ b σ Φ) :
    PairResult P F X Y u v (SHEClosed.Joint.scaling 2 γ) σ Φ := by
  rw [← Theory15.white_universe.{w,z} hg] at spec
  have px := (gaussian_iff hμ).mpr hx
  have py := (gaussian_iff hμ).mpr hy
  have c : Coupled .white P F γ μ μ X Y u v := ⟨W,px,py⟩
  obtain ⟨mx,vx⟩ := gaussianMassVariation hx
  obtain ⟨my,vy⟩ := gaussianMassVariation hy
  have grid := uniform_grid (j := .white) out c
  simp only [Driver.order] at grid
  exact pair_result (α := 2) (k := SHEClosed.Joint.scaling 2 γ) px.paths py.paths
    mx my vx vy spec.meas spec.dom (white_marginal px spec) (white_marginal py spec) grid

theorem jump_integrated {a : Stable.Index} {D : Stable.MarkedPRM a P F} (hμ : μ ≠ 0)
    (hx : Stable.LocalWeakSolution D γ μ X u) (hy : Stable.LocalWeakSolution D γ μ Y v)
    (hg : 1/a.val ≤ γ ∧ γ < 1)
    (spec : OneWidth (Shift.jumpKernel.{z} (b := a) hg) (SHEClosed.Joint.scaling a.val γ) σ Φ)
    (out : UniformLocal.{w} (.jump a) γ b σ Φ) :
    PairResult P F X Y u v (SHEClosed.Joint.scaling a.val γ) σ Φ := by
  rw [← Theory15.jump_universe.{w,z} (b := a) hg] at spec
  have px := (stable_iff hμ).mpr hx
  have py := (stable_iff hμ).mpr hy
  have c : Coupled (.jump a) P F γ μ μ X Y u v := ⟨D,px,py⟩
  obtain ⟨mx,vx⟩ := stableMassVariation hx
  obtain ⟨my,vy⟩ := stableMassVariation hy
  have grid := uniform_grid (j := .jump a) out c
  simp only [Driver.order] at grid
  exact pair_result (α := a.val) (k := SHEClosed.Joint.scaling a.val γ) px.paths py.paths
    mx my vx vy spec.meas spec.dom (jump_marginal px spec) (jump_marginal py spec) grid

end

theorem white_physical (hg : 1/2 ≤ γ ∧ γ < 1) (ret : WhiteReturn.{r} γ ρ)
    (spec : OneWidth (Shift.whiteKernel.{z} hg) (SHEClosed.Joint.scaling 2 γ) σ Φ)
    (probeB : ProbeBounds (Shift.whiteKernel.{z} hg) (SHEClosed.Joint.scaling 2 γ) σ)
    (hb : 0 < b) (lin : WindowLinear.{w} .white γ b) (low : WindowLow.{w} .white γ b)
    (rig : UniformRigid.{w} .white γ b σ Φ)
    (rate : 1 ≤ SHEClosed.Joint.scaling 2 γ + ρ) :
    ∀ μ : FiniteMeasure ℝ, μ ≠ 0 → Gaussian.PathwiseUnique.{w} γ μ := by
  rw [white_return_identification hg ret probeB] at rate
  rw [← Theory15.white_universe.{w,z} hg] at spec
  have out := white_uniform hg spec hb lin low rig
  intro μ hμ S mS Q iQ G rc cp W A B f g hx hy
  exact (white_integrated hμ hx.weakSolution hy.weakSolution hg spec out).unique rate

theorem jump_physical (a : Stable.Index) (hg : 1/a.val ≤ γ ∧ γ < 1)
    (ret : JumpReturn.{r} a γ ρ)
    (spec : OneWidth (Shift.jumpKernel.{z} (b := a) hg) (SHEClosed.Joint.scaling a.val γ) σ Φ)
    (probeB : ProbeBounds (Shift.jumpKernel.{z} (b := a) hg) (SHEClosed.Joint.scaling a.val γ) σ)
    (low : WindowLow.{w} (.jump a) γ (cutoff a))
    (rig : UniformRigid.{w} (.jump a) γ (cutoff a) σ Φ)
    (rate : 1 ≤ SHEClosed.Joint.scaling a.val γ + ρ) :
    ∀ μ : FiniteMeasure ℝ, μ ≠ 0 →
      Stable.SameNoise.{w} a γ μ true ∧ Stable.SameNoise.{w} a γ μ false := by
  rw [jump_return_identification a hg ret probeB] at rate
  rw [← Theory15.jump_universe.{w,z} (b := a) hg] at spec
  have out := jump_uniform a hg spec low rig
  intro μ hμ
  suffices z : Stable.SameNoise.{w} a γ μ true from ⟨z,(Stable.sameNoise_iff a γ μ).mp z⟩
  intro S mS Q iQ G rc cp D A B f g hx hy
  simp only [ite_true] at hx hy
  exact (jump_integrated hμ hx.weakSolution hy.weakSolution hg spec out).unique rate

end CriticalGeometry.DF5

#check @CriticalGeometry.DF5.white_integrated
#print axioms CriticalGeometry.DF5.white_integrated
#check @CriticalGeometry.DF5.jump_integrated
#print axioms CriticalGeometry.DF5.jump_integrated
#check @CriticalGeometry.DF5.white_physical
#print axioms CriticalGeometry.DF5.white_physical
#check @CriticalGeometry.DF5.jump_physical
#print axioms CriticalGeometry.DF5.jump_physical
