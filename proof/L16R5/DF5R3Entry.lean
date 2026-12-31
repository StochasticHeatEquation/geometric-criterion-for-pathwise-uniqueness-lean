import DF5R3WhiteWindow
import L16R5.DF5Entry

/-! Specialize the production critical implication at the Walsh threshold.
Only the two one-field hypotheses replace the former comparison hypothesis. -/
open MeasureTheory Set Filter Unified SheTheorem ProbabilityTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace CriticalGeometry.DF5

set_option maxHeartbeats 1200000

universe w z r v
variable {γ ρ σ : ℝ} {Φ : FiniteMeasure ℝ → ℝ}

def WhiteData (γ : ℝ) : Prop :=
  ∀ {S : Type w} [mS : MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]
    {G : Filtration ℝ≥0 mS} [G.IsRightContinuous] [G.IsComplete Q]
    {W : WhiteNoise Q G} {μ : FiniteMeasure ℝ} {X : Paths.Process S} {u : Paths.Field S},
    Gaussian.Solution W γ μ X u →
      Local20.Window.White.PositiveWindows W ∧ ∀ T, Local20.Window.SpaceMean Q u T

theorem white_windows (data : WhiteData.{w} γ) :
    WindowLinear.{w} .white γ Local20.whiteThreshold := by
  refine ⟨Local20.errorCost (Tail.gaussConst 1),Local20.errorCost_pos _,?_⟩
  intro S mS Q iQ G rc cp μ ν X Y u v c h hh hu l hl x
  obtain ⟨W,hx,hy⟩ := c
  obtain ⟨pos,mx⟩ := data hx
  have hw := Local20.Window.White.physical hx hy pos mx (data hy).2
    ((show (0:ℝ)<400*h by positivity).trans hl) hh x
    (Local20.Window.White.white_balance hx.admissible.2)
    (Local20.threshold_pos 2 (Tail.gaussConst 1)) le_rfl
  exact (Local20.Window.witness_iff (P:=Q) (F:=G) _ _ _ _ _ _ _).mpr hw

theorem white_linear
    {S : Type w} [mS : MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]
    {G : Filtration ℝ≥0 mS} [G.IsRightContinuous] [G.IsComplete Q]
    {W : WhiteNoise Q G} {μ ν : FiniteMeasure ℝ} {X Y : Paths.Process S} {u v : Paths.Field S}
    (hx : Gaussian.Solution W γ μ X u) (hy : Gaussian.Solution W γ ν Y v)
    (pos : Local20.Window.White.PositiveWindows W)
    (mx : ∀ T, Local20.Window.SpaceMean Q u T) (my : ∀ T, Local20.Window.SpaceMean Q v T) :
    linearInput Q G X Y u v 2 γ Local20.whiteThreshold (SHEClosed.Joint.scaling 2 γ) :=
  Local20.Window.White.linear_input_white hx hy pos mx my
    (Local20.threshold_pos 2 (Tail.gaussConst 1)) le_rfl

theorem white_critical_windows (hg : 1/2 ≤ γ ∧ γ < 1) (ret : WhiteReturn.{r} γ ρ)
    (spec : OneWidth (Shift.whiteKernel.{z} hg) (SHEClosed.Joint.scaling 2 γ) σ Φ)
    (probeB : ProbeBounds (Shift.whiteKernel.{z} hg) (SHEClosed.Joint.scaling 2 γ) σ)
    (data : WhiteData.{w} γ) (low : WindowLow.{w} .white γ Local20.whiteThreshold)
    (seq : RigiditySequence.{v} .white γ σ Φ)
    (capture : PairRestart.{v,w} .white γ Local20.whiteThreshold σ Φ)
    (rate : 1 ≤ SHEClosed.Joint.scaling 2 γ + ρ) :
    ∀ μ : FiniteMeasure ℝ, μ ≠ 0 → Gaussian.PathwiseUnique.{w} γ μ :=
  white_from_sequence hg ret spec probeB (Local20.threshold_pos 2 (Tail.gaussConst 1))
    (white_windows data) low seq capture rate

end CriticalGeometry.DF5

#check @CriticalGeometry.DF5.WhiteData
#print axioms CriticalGeometry.DF5.WhiteData
#check @CriticalGeometry.DF5.white_windows
#print axioms CriticalGeometry.DF5.white_windows
#check @CriticalGeometry.DF5.white_linear
#print axioms CriticalGeometry.DF5.white_linear
#check @CriticalGeometry.DF5.white_critical_windows
#print axioms CriticalGeometry.DF5.white_critical_windows
