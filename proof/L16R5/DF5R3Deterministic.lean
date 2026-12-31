import L16R5.DF5R3Slab
import L16R5.DF5R3Entry

/-! Critical implication after the deterministic-time restart. The remaining
deterministic estimate concerns unconditioned solutions in physical units. -/
open MeasureTheory Set Filter Unified SheTheorem ProbabilityTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace CriticalGeometry.DF5
open SHEUnified.Group11.Fibre.DF5

set_option maxHeartbeats 1200000

universe w z r
variable {γ ρ σ : ℝ} {Φ : FiniteMeasure ℝ → ℝ}

theorem white_deterministic (hg : 1/2 ≤ γ ∧ γ < 1) (ret : WhiteReturn.{r} γ ρ)
    (spec : OneWidth (Shift.whiteKernel.{z} hg) (SHEClosed.Joint.scaling 2 γ) σ Φ)
    (probeB : ProbeBounds (Shift.whiteKernel.{z} hg) (SHEClosed.Joint.scaling 2 γ) σ)
    (data : WhiteData.{w} γ) (low : WindowLow.{w} .white γ Local20.whiteThreshold)
    (det : Deterministic.{0} .white γ σ Φ)
    (rate : 1 ≤ SHEClosed.Joint.scaling 2 γ + ρ) :
    ∀ μ : FiniteMeasure ℝ, μ ≠ 0 → Gaussian.PathwiseUnique.{w} γ μ :=
  white_physical hg ret spec probeB (Local20.threshold_pos 2 (Tail.gaussConst 1))
    (white_windows data) low (white_rigid spec.meas spec.dom det) rate

theorem jump_deterministic (a : Stable.Index) (hg : 1/a.val ≤ γ ∧ γ < 1)
    (ret : JumpReturn.{r} a γ ρ)
    (spec : OneWidth (Shift.jumpKernel.{z} (b := a) hg) (SHEClosed.Joint.scaling a.val γ) σ Φ)
    (probeB : ProbeBounds (Shift.jumpKernel.{z} (b := a) hg) (SHEClosed.Joint.scaling a.val γ) σ)
    (low : WindowLow.{w} (.jump a) γ (cutoff a))
    (det : Deterministic.{w} (.jump a) γ σ Φ)
    (rate : 1 ≤ SHEClosed.Joint.scaling a.val γ + ρ) :
    ∀ μ : FiniteMeasure ℝ, μ ≠ 0 →
      Stable.SameNoise.{w} a γ μ true ∧ Stable.SameNoise.{w} a γ μ false :=
  jump_physical a hg ret spec probeB low (jump_rigid a spec.meas spec.dom det) rate

end CriticalGeometry.DF5

#check @CriticalGeometry.DF5.white_deterministic
#print axioms CriticalGeometry.DF5.white_deterministic
#check @CriticalGeometry.DF5.jump_deterministic
#print axioms CriticalGeometry.DF5.jump_deterministic
