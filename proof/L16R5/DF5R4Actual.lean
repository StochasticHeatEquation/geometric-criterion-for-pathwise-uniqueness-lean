import L16R5.DF5R4Capture

/-! Direct applications using the joint restart theorem and the independent
physical nonnegativity estimate. Only the sequential implication of
common-noise rigidity is consumed. -/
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


theorem white_local_actual (hg : 1/2 ≤ γ ∧ γ < 1)
    (spec : OneWidth (Shift.whiteKernel.{z} hg) (SHEClosed.Joint.scaling 2 γ) σ Φ)
    (data : WhiteData.{w} γ) (low : WindowLow.{w} .white γ Local20.whiteThreshold)
    (seq : RigiditySequence.{0} .white γ σ Φ) :
    UniformLocal.{w} .white γ Local20.whiteThreshold σ Φ :=
  white_laws hg spec (Local20.threshold_pos 2 (Tail.gaussConst 1)) (white_windows data) low seq
    (white_capture spec.meas spec.dom)

theorem white_integrated_actual {W : WhiteNoise P F} (hμ : μ ≠ 0)
    (hx : Gaussian.WeakSolution W γ μ X u)
    (hy : Gaussian.WeakSolution W γ μ Y v)
    (hg : 1/2 ≤ γ ∧ γ < 1)
    (spec : OneWidth (Shift.whiteKernel.{z} hg) (SHEClosed.Joint.scaling 2 γ) σ Φ)
    (data : WhiteData.{w} γ) (low : WindowLow.{w} .white γ Local20.whiteThreshold)
    (seq : RigiditySequence.{0} .white γ σ Φ) :
    PairResult P F X Y u v (SHEClosed.Joint.scaling 2 γ) σ Φ :=
  white_integrated hμ hx hy hg spec (white_local_actual hg spec data low seq)

theorem white_critical_actual (hg : 1/2 ≤ γ ∧ γ < 1)
    (ret : WhiteReturn.{r} γ ρ)
    (spec : OneWidth (Shift.whiteKernel.{z} hg) (SHEClosed.Joint.scaling 2 γ) σ Φ)
    (probeB : ProbeBounds (Shift.whiteKernel.{z} hg) (SHEClosed.Joint.scaling 2 γ) σ)
    (data : WhiteData.{w} γ) (low : WindowLow.{w} .white γ Local20.whiteThreshold)
    (seq : RigiditySequence.{0} .white γ σ Φ)
    (rate : 1 ≤ SHEClosed.Joint.scaling 2 γ + ρ) :
    ∀ μ : FiniteMeasure ℝ, μ ≠ 0 → Gaussian.PathwiseUnique.{w} γ μ :=
  white_from_sequence hg ret spec probeB (Local20.threshold_pos 2 (Tail.gaussConst 1)) (white_windows data) low seq
    (white_capture spec.meas spec.dom) rate

theorem jump_local_actual (a : Stable.Index) (hg : 1/a.val ≤ γ ∧ γ < 1)
    (spec : OneWidth (Shift.jumpKernel.{z} (b := a) hg) (SHEClosed.Joint.scaling a.val γ) σ Φ)
    (low : WindowLow.{w} (.jump a) γ (cutoff a))
    (seq : RigiditySequence.{w} (.jump a) γ σ Φ) :
    UniformLocal.{w} (.jump a) γ (cutoff a) σ Φ :=
  jump_laws a hg spec low seq
    (jump_capture a spec.meas spec.dom)

theorem jump_integrated_actual {a : Stable.Index} {D : Stable.MarkedPRM a P F} (hμ : μ ≠ 0)
    (hx : Stable.LocalWeakSolution D γ μ X u)
    (hy : Stable.LocalWeakSolution D γ μ Y v)
    (hg : 1/a.val ≤ γ ∧ γ < 1)
    (spec : OneWidth (Shift.jumpKernel.{z} (b := a) hg) (SHEClosed.Joint.scaling a.val γ) σ Φ)
    (low : WindowLow.{w} (.jump a) γ (cutoff a))
    (seq : RigiditySequence.{w} (.jump a) γ σ Φ) :
    PairResult P F X Y u v (SHEClosed.Joint.scaling a.val γ) σ Φ :=
  jump_integrated hμ hx hy hg spec (jump_local_actual a hg spec low seq)

theorem jump_critical_actual (a : Stable.Index) (hg : 1/a.val ≤ γ ∧ γ < 1)
    (ret : JumpReturn.{r} a γ ρ)
    (spec : OneWidth (Shift.jumpKernel.{z} (b := a) hg) (SHEClosed.Joint.scaling a.val γ) σ Φ)
    (probeB : ProbeBounds (Shift.jumpKernel.{z} (b := a) hg) (SHEClosed.Joint.scaling a.val γ) σ)
    (low : WindowLow.{w} (.jump a) γ (cutoff a))
    (seq : RigiditySequence.{w} (.jump a) γ σ Φ)
    (rate : 1 ≤ SHEClosed.Joint.scaling a.val γ + ρ) :
    ∀ μ : FiniteMeasure ℝ, μ ≠ 0 → Stable.SameNoise.{w} a γ μ true ∧ Stable.SameNoise.{w} a γ μ false :=
  jump_from_sequence a hg ret spec probeB low seq
    (jump_capture a spec.meas spec.dom) rate

end CriticalGeometry.DF5

#check @CriticalGeometry.DF5.white_local_actual
#print axioms CriticalGeometry.DF5.white_local_actual
#check @CriticalGeometry.DF5.white_integrated_actual
#print axioms CriticalGeometry.DF5.white_integrated_actual
#check @CriticalGeometry.DF5.white_critical_actual
#print axioms CriticalGeometry.DF5.white_critical_actual
#check @CriticalGeometry.DF5.jump_local_actual
#print axioms CriticalGeometry.DF5.jump_local_actual
#check @CriticalGeometry.DF5.jump_integrated_actual
#print axioms CriticalGeometry.DF5.jump_integrated_actual
#check @CriticalGeometry.DF5.jump_critical_actual
#print axioms CriticalGeometry.DF5.jump_critical_actual
