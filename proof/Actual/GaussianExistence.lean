import Actual.GaussianJoint
import Actual.FullSolution
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Tight
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open ProbabilityTheory PathSpace Regularity
variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] (D : MarkedPRM δ P F)
    (μ : FiniteMeasure ℝ) (hμ : μ ≠ 0) (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1)

include D hμ hg hg' in
/-- A marked source supplies the prelimit stages. The limiting space carries
the full Borel white noise constructed from these stages, with independent
future in the usual filtration of both the field and the grid observations. -/
theorem gaussian_exists :
    ∃ (ν : ProbabilityMeasure State)
      (G : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Samples ν))) (W : WhiteNoise (sampleLaw ν) G)
      (_ : G.IsComplete (sampleLaw ν)) (_ : G.IsRightContinuous),
      path (display (Prod.fst ∘ sampleState ν)) = Prod.fst ∘ sampleState ν ∧
      ∃ Y : Paths.Process (Samples ν), Gaussian.Solution W γ μ Y (display (Prod.fst ∘ sampleState ν)) := by
  let j := fun n : ℕ => n+1
  have hp : ∀ n, 0 < j n := fun _ => Nat.succ_pos _
  have hj : StrictMono j := fun _ _ h => Nat.succ_lt_succ h
  obtain ⟨φ,ν,G,W,hφ,h,law⟩ :=
    gaussian_joint (fun _ => D) μ hp hj.tendsto_atTop .power hg hg'
  let _ : G.IsComplete (sampleLaw ν) := h.complete
  let _ : G.IsRightContinuous := h.right
  refine ⟨ν,G,W,h.complete,h.right,?_⟩
  exact gaussian_full W (fun _ => D) μ hμ (k:=j ∘ φ) (fun n => hp (φ n))
    (hj.comp hφ).tendsto_atTop hg hg' h.visible law

end SHEClosed.Actual.Tight
