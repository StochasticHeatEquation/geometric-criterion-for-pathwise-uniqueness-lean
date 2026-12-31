import L16R5.DF5R4Actual
import DF5R4WhiteMean

/-! All dependence on a separate space-time L² mean is discharged.
An actual nonnegative-start linear Walsh theorem remains explicit. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open scoped NNReal ENNReal Topology
noncomputable section
namespace CriticalGeometry.DF5
open SHEUnified.Group11.Fibre.DF5
set_option maxHeartbeats 1800000
universe w r z
variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P] {j : Driver}
    {X Y : Paths.Process Ω} {u v : Paths.Field Ω} {μ ν : FiniteMeasure ℝ}
    {k h γ ρ σ : ℝ} {x : ℝ} {Φ : FiniteMeasure ℝ → ℝ}



def WhitePositiveInput (γ : ℝ) : Prop :=
  ∀ {S : Type w} [mS : MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]
    {G : Filtration ℝ≥0 mS} [G.IsRightContinuous] [G.IsComplete Q]
    {W : WhiteNoise Q G} {μ : FiniteMeasure ℝ} {X : Paths.Process S} {u : Paths.Field S},
    Gaussian.Solution W γ μ X u → Local20.Window.White.PositiveWindows W

theorem white_data (pos : WhitePositiveInput.{w} γ) : WhiteData.{w} γ := by
  intro S mS Q iQ G rg cg W μ X u hx
  exact ⟨pos hx,Local20.Window.White.white_space_mean hx⟩

theorem white_input {W : WhiteNoise P F} (hx : Gaussian.Solution W γ μ X u)
    (hy : Gaussian.Solution W γ ν Y v) (pos : Local20.Window.White.PositiveWindows W)
    {B : ℝ} (hb : 0 < B) (hu : B ≤ Local20.whiteThreshold) :
    linearInput P F X Y u v 2 γ B (SHEClosed.Joint.scaling 2 γ) :=
  Local20.Window.White.linear_input_white hx hy pos (Local20.Window.White.white_space_mean hx)
    (Local20.Window.White.white_space_mean hy) hb hu

theorem white_local_positive (hg : 1/2 ≤ γ ∧ γ < 1)
    (spec : OneWidth (Shift.whiteKernel.{z} hg) (SHEClosed.Joint.scaling 2 γ) σ Φ)
    (pos : WhitePositiveInput.{w} γ) (low : WindowLow.{w} .white γ Local20.whiteThreshold)
    (seq : RigiditySequence.{0} .white γ σ Φ) :
    UniformLocal.{w} .white γ Local20.whiteThreshold σ Φ :=
  white_local_actual hg spec (white_data pos) low seq

theorem white_integrated_positive {W : WhiteNoise P F} (hμ : μ ≠ 0)
    (hx : Gaussian.WeakSolution W γ μ X u)
    (hy : Gaussian.WeakSolution W γ μ Y v)
    (hg : 1/2 ≤ γ ∧ γ < 1)
    (spec : OneWidth (Shift.whiteKernel.{z} hg) (SHEClosed.Joint.scaling 2 γ) σ Φ)
    (pos : WhitePositiveInput.{w} γ) (low : WindowLow.{w} .white γ Local20.whiteThreshold)
    (seq : RigiditySequence.{0} .white γ σ Φ) :
    PairResult P F X Y u v (SHEClosed.Joint.scaling 2 γ) σ Φ :=
  white_integrated_actual hμ hx hy hg spec (white_data pos) low seq

theorem white_critical_positive (hg : 1/2 ≤ γ ∧ γ < 1)
    (ret : WhiteReturn.{r} γ ρ)
    (spec : OneWidth (Shift.whiteKernel.{z} hg) (SHEClosed.Joint.scaling 2 γ) σ Φ)
    (probeB : ProbeBounds (Shift.whiteKernel.{z} hg) (SHEClosed.Joint.scaling 2 γ) σ)
    (pos : WhitePositiveInput.{w} γ) (low : WindowLow.{w} .white γ Local20.whiteThreshold)
    (seq : RigiditySequence.{0} .white γ σ Φ)
    (rate : 1 ≤ SHEClosed.Joint.scaling 2 γ + ρ) :
    ∀ μ : FiniteMeasure ℝ, μ ≠ 0 → Gaussian.PathwiseUnique.{w} γ μ :=
  white_critical_actual hg ret spec probeB (white_data pos) low seq rate

end CriticalGeometry.DF5

#check @CriticalGeometry.DF5.white_data
#print axioms CriticalGeometry.DF5.white_data
#check @CriticalGeometry.DF5.white_input
#print axioms CriticalGeometry.DF5.white_input
#check @CriticalGeometry.DF5.white_local_positive
#print axioms CriticalGeometry.DF5.white_local_positive
#check @CriticalGeometry.DF5.white_integrated_positive
#print axioms CriticalGeometry.DF5.white_integrated_positive
#check @CriticalGeometry.DF5.white_critical_positive
#print axioms CriticalGeometry.DF5.white_critical_positive
