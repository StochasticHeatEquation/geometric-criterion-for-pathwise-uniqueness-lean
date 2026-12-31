import JointTransport.Core
import Unified.Theory11.NoiseVarianceTransferred14
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified Unified.Stable Unified.Couple
open scoped NNReal ENNReal Topology
namespace SHEG14.VarianceLaw
universe u v
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
  {a : Index} {W : WhiteNoise P F} {D : MarkedPRM a P F}
  {γ : ℝ} {μ : FiniteMeasure ℝ} {Z : Paths.Process Ω} {u₀ : Paths.Field Ω}

/-- Arbitrary original usual solution: no hypothesis that its sample space
has a standard-Borel core. Construct such a realization from the full joint
path and original Gaussian driver, then apply the conditional variance law. -/
theorem white_variance_v8 (h : Gaussian.Solution W γ μ Z u₀)
    (hp : detected P (whiteInput W) Z) : WhiteSeparation.{v} γ μ := by
  obtain ⟨Δ,d,Q,hQ,G,hc,hr,V,A,x,hco,k,he⟩ :=
    Unified.JointTransport.transfer_core_mass_white.{v} h
  exact white_on_transferred_joint h k hco he hp

/-- Original full stable marked random measure; the transfer constructs the
usual target filtration and actual solution before common-driver coupling. -/
theorem stable_variance_v8 (h : LocalSolution D γ μ Z u₀)
    (hp : detected P (jumpInput D) Z) : JumpSeparation.{v} a γ μ := by
  obtain ⟨Δ,d,Q,hQ,G,hc,hr,J,A,x,hco,k,he⟩ :=
    Unified.JointTransport.transfer_core_mass_mark.{v} h
  exact jump_on_transferred_joint h k hco he hp

end SHEG14.VarianceLaw
#print axioms SHEG14.VarianceLaw.white_variance_v8
#print axioms SHEG14.VarianceLaw.stable_variance_v8
