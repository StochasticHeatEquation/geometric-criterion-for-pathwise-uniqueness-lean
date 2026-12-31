import L16R5.DF5Pairs
import DF5Return

/-! Conditional reduction on the original sample spaces.  The Dirac
    witness, the spectral law, and the compared solutions need not be
    chosen in the same universe.  No Hausdorff bound is assumed to imply
    agreement. The two final corollaries use only algebra on the exponent. -/
open MeasureTheory Set Filter Unified SheTheorem ProbabilityTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace CriticalGeometry.DF5

set_option maxHeartbeats 1200000


universe w r z
variable {γ ρ σ : ℝ} {Φ : FiniteMeasure ℝ → ℝ}

def WhiteTests (γ σ : ℝ) (Φ : FiniteMeasure ℝ → ℝ) : Prop :=
  ∀ μ : FiniteMeasure ℝ, μ ≠ 0 →
    ∀ {S : Type w} [mS : MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]
      {G : Filtration ℝ≥0 mS} [G.IsRightContinuous] [G.IsComplete Q] (W : WhiteNoise Q G)
      {A B : Paths.Process S} {u v : Paths.Field S},
      Gaussian.Solution W γ μ A u → Gaussian.Solution W γ μ B v →
        WhiteControl Q G A B u v γ σ Φ

def JumpTests (a : Stable.Index) (γ σ : ℝ) (Φ : FiniteMeasure ℝ → ℝ) : Prop :=
  ∀ μ : FiniteMeasure ℝ, μ ≠ 0 →
    ∀ {S : Type w} [mS : MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]
      {G : Filtration ℝ≥0 mS} [G.IsRightContinuous] [G.IsComplete Q] (D : Stable.MarkedPRM a Q G)
      {A B : Paths.Process S} {u v : Paths.Field S},
      Stable.LocalSolution D γ μ A u → Stable.LocalSolution D γ μ B v →
        JumpControl Q G A B u v a γ σ Φ

theorem white_critical (hg : 1/2 ≤ γ ∧ γ < 1) (ret : WhiteReturn.{r} γ ρ)
    (spec : OneWidth (Shift.whiteKernel.{z} hg) (SHEClosed.Joint.scaling 2 γ) σ Φ)
    (probeB : ProbeBounds (Shift.whiteKernel.{z} hg) (SHEClosed.Joint.scaling 2 γ) σ)
    (tests : WhiteTests.{w} γ σ Φ) (rate : 1 ≤ SHEClosed.Joint.scaling 2 γ + ρ) :
    ∀ μ : FiniteMeasure ℝ, μ ≠ 0 → Gaussian.PathwiseUnique.{w} γ μ := by
  have eq := white_return_identification hg ret probeB
  rw [eq] at rate
  rw [← Theory15.white_universe.{w,z} hg] at spec
  intro μ hμ S mS Q iQ G rc cp W A B u v hx hy
  exact (white_pair hx hy spec (tests μ hμ W hx hy)).unique rate

theorem jump_critical (a : Stable.Index) (hg : 1/a.val ≤ γ ∧ γ < 1)
    (ret : JumpReturn.{r} a γ ρ)
    (spec : OneWidth (Shift.jumpKernel.{z} (b := a) hg) (SHEClosed.Joint.scaling a.val γ) σ Φ)
    (probeB : ProbeBounds (Shift.jumpKernel.{z} (b := a) hg) (SHEClosed.Joint.scaling a.val γ) σ)
    (tests : JumpTests.{w} a γ σ Φ) (rate : 1 ≤ SHEClosed.Joint.scaling a.val γ + ρ) :
    ∀ μ : FiniteMeasure ℝ, μ ≠ 0 →
      Stable.SameNoise.{w} a γ μ true ∧ Stable.SameNoise.{w} a γ μ false := by
  have eq := jump_return_identification a hg ret probeB
  rw [eq] at rate
  rw [← Theory15.jump_universe.{w,z} (b := a) hg] at spec
  intro μ hμ
  suffices z : Stable.SameNoise.{w} a γ μ true from ⟨z,(Stable.sameNoise_iff a γ μ).mp z⟩
  intro S mS Q iQ G rc cp D A B u v hx hy
  simp only [ite_true] at hx hy
  exact (jump_pair hx hy spec (tests μ hμ D hx hy)).unique rate

theorem white_critical_dim (hg : 1/2 ≤ γ ∧ γ < 1) (ret : WhiteReturn.{r} γ ρ)
    (spec : OneWidth (Shift.whiteKernel.{z} hg) (SHEClosed.Joint.scaling 2 γ) σ Φ)
    (probeB : ProbeBounds (Shift.whiteKernel.{z} hg) (SHEClosed.Joint.scaling 2 γ) σ)
    (tests : WhiteTests.{w} γ σ Φ)
    (dim : 1 - 2 * ρ ≤ (3 - 2) / (2 * (1 - γ)) - 1) :
    ∀ μ : FiniteMeasure ℝ, μ ≠ 0 → Gaussian.PathwiseUnique.{w} γ μ :=
  white_critical hg ret spec probeB tests
    ((threshold (by norm_num : (1:ℝ) < 2) le_rfl hg.1 hg.2).mp dim)

theorem jump_critical_dim (a : Stable.Index) (hg : 1/a.val ≤ γ ∧ γ < 1)
    (ret : JumpReturn.{r} a γ ρ)
    (spec : OneWidth (Shift.jumpKernel.{z} (b := a) hg) (SHEClosed.Joint.scaling a.val γ) σ Φ)
    (probeB : ProbeBounds (Shift.jumpKernel.{z} (b := a) hg) (SHEClosed.Joint.scaling a.val γ) σ)
    (tests : JumpTests.{w} a γ σ Φ)
    (dim : 1 - 2 * ρ ≤ (3 - a.val) / (a.val * (1 - γ)) - 1) :
    ∀ μ : FiniteMeasure ℝ, μ ≠ 0 →
      Stable.SameNoise.{w} a γ μ true ∧ Stable.SameNoise.{w} a γ μ false :=
  jump_critical a hg ret spec probeB tests
    ((threshold a.property.1 a.property.2.le hg.1 hg.2).mp dim)

end CriticalGeometry.DF5

#check @CriticalGeometry.DF5.WhiteTests
#print axioms CriticalGeometry.DF5.WhiteTests
#check @CriticalGeometry.DF5.JumpTests
#print axioms CriticalGeometry.DF5.JumpTests
#check @CriticalGeometry.DF5.white_critical
#print axioms CriticalGeometry.DF5.white_critical
#check @CriticalGeometry.DF5.jump_critical
#print axioms CriticalGeometry.DF5.jump_critical
#check @CriticalGeometry.DF5.white_critical_dim
#print axioms CriticalGeometry.DF5.white_critical_dim
#check @CriticalGeometry.DF5.jump_critical_dim
#print axioms CriticalGeometry.DF5.jump_critical_dim
