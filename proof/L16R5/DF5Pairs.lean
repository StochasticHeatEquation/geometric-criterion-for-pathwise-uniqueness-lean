import L16R5.DF5Integrated
import DF5Local
import DF5Stable
import FirstInputs

/-! One fixed measurable sequence, used for the positive integral and
    for the comparison inequality.  The estimates precede the threshold.
    Only the final all-time equality needs the non-strict threshold. -/
open MeasureTheory Set Filter Unified SheTheorem ProbabilityTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace CriticalGeometry.DF5

set_option maxHeartbeats 1200000


universe w
variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {μ : FiniteMeasure ℝ} {X Y : Paths.Process Ω}
    {u v : Paths.Field Ω} {α γ k h s ρ : ℝ}

variable {Φ : FiniteMeasure ℝ → ℝ}

structure PairResult (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 m)
    (X Y : Paths.Process Ω) (u v : Paths.Field Ω) (k ρ : ℝ) (Φ : FiniteMeasure ℝ → ℝ) : Prop where
  bound : localInput P F Φ X Y k ρ (sectionError P F X Y u v k)
  any_version : ∀ E, errorInput P F X Y u v k E → Small P E ρ
  common_version :
    let G := meanGap P (realPath X) (realPath Y)
    ∃ E, errorInput P F X Y u v k E ∧ Small P E ρ ∧
      ∀ n, ∀ᵐ s ∂volume.restrict (Ioi (400*scale n)),
        (∫ r in Icc (0:ℝ) 1, G (s+scale n*r) - Real.exp (scale n*r/2) * G s) ≤
          scale n ^ k * spatialError P E n s
  unique : 1 ≤ k+ρ → ∀ᵐ w ∂P, ∀ t, X t w = Y t w

theorem pair_result (px : Paths.PathData P F α μ X u)
    (py : Paths.PathData P F α μ Y v)
    (mx : massInput P μ X) (my : massInput P μ Y)
    (vx : variationInput P μ X) (vy : variationInput P μ Y)
    (mf : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (sx : Marginal P F X k ρ Φ) (sy : Marginal P F Y k ρ Φ)
    (loc : localInput P F Φ X Y k ρ (sectionError P F X Y u v k)) :
    PairResult P F X Y u v k ρ Φ := by
  have allE : ∀ E, errorInput P F X Y u v k E → Small P E ρ :=
    fun _ ei => integrated px py mf dom sx sy ei (change_version ei loc)
  obtain ⟨E,ei⟩ := error_sequence px py k
  have sm := allE E ei
  exact ⟨loc,allE,⟨E,ei,sm,weighted_sequence px py mx my ei⟩,
    fun rate => collapse px py mx my vx vy rate ei sm⟩

variable [F.IsRightContinuous] [F.IsComplete P]

def WhiteControl (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 m)
    (X Y : Paths.Process Ω) (u v : Paths.Field Ω) (γ ρ : ℝ) (Φ : FiniteMeasure ℝ → ℝ) : Prop :=
  let k := SHEClosed.Joint.scaling 2 γ
  rigidityInput P F Φ X Y u v γ k ρ ∧
  ∃ b : ℝ, 0 < b ∧ linearInput P F X Y u v 2 γ b k ∧
    lowInput P F X u 2 γ b k ∧ lowInput P F Y v 2 γ b k

def JumpControl (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 m)
    (X Y : Paths.Process Ω) (u v : Paths.Field Ω) (a : Stable.Index)
    (γ ρ : ℝ) (Φ : FiniteMeasure ℝ → ℝ) : Prop :=
  let k := SHEClosed.Joint.scaling a.val γ
  rigidityInput P F Φ X Y u v γ k ρ ∧
    lowInput P F X u a.val γ (cutoff a) k ∧ lowInput P F Y v a.val γ (cutoff a) k

theorem white_pair {W : WhiteNoise P F} (hx : Gaussian.Solution W γ μ X u)
    (hy : Gaussian.Solution W γ μ Y v)
    (spec : OneWidth (Shift.whiteKernel.{w} hx.admissible) (SHEClosed.Joint.scaling 2 γ) ρ Φ)
    (controls : WhiteControl P F X Y u v γ ρ Φ) :
    PairResult P F X Y u v (SHEClosed.Joint.scaling 2 γ) ρ Φ := by
  have sx := white_marginal hx spec
  have sy := white_marginal hy spec
  obtain ⟨mx,vx⟩ := gaussianMassVariation hx.weakSolution
  obtain ⟨my,vy⟩ := gaussianMassVariation hy.weakSolution
  obtain ⟨rig,b,hb,lin,lx,ly⟩ := controls
  exact pair_result hx.paths hy.paths mx my vx vy spec.meas spec.dom sx sy
    (local_via_descent (by norm_num : (1:ℝ) < 2) le_rfl hx.admissible.1 hx.admissible.2
      hx.paths hy.paths spec.meas spec.dom sx sy (gaussianFirst hx.weakSolution)
      (gaussianFirst hy.weakSolution) hb lx ly lin rig)

theorem jump_pair {a : Stable.Index} {D : Stable.MarkedPRM a P F}
    (hx : Stable.LocalSolution D γ μ X u) (hy : Stable.LocalSolution D γ μ Y v)
    (spec : OneWidth (Shift.jumpKernel.{w} (b := a) hx.admissible)
      (SHEClosed.Joint.scaling a.val γ) ρ Φ)
    (controls : JumpControl P F X Y u v a γ ρ Φ) :
    PairResult P F X Y u v (SHEClosed.Joint.scaling a.val γ) ρ Φ := by
  have sx := jump_marginal hx spec
  have sy := jump_marginal hy spec
  obtain ⟨mx,vx⟩ := stableMassVariation hx.weakSolution
  obtain ⟨my,vy⟩ := stableMassVariation hy.weakSolution
  obtain ⟨rig,lx,ly⟩ := controls
  exact pair_result hx.paths hy.paths mx my vx vy spec.meas spec.dom sx sy
    (local_via_descent a.property.1 a.property.2.le hx.admissible.1 hx.admissible.2
      hx.paths hy.paths spec.meas spec.dom sx sy (stableFirst hx.weakSolution)
      (stableFirst hy.weakSolution) (cutoff_pos a) lx ly (stable_linear hx hy) rig)

end CriticalGeometry.DF5

#check @CriticalGeometry.DF5.PairResult
#print axioms CriticalGeometry.DF5.PairResult
#check @CriticalGeometry.DF5.pair_result
#print axioms CriticalGeometry.DF5.pair_result
#check @CriticalGeometry.DF5.WhiteControl
#print axioms CriticalGeometry.DF5.WhiteControl
#check @CriticalGeometry.DF5.JumpControl
#print axioms CriticalGeometry.DF5.JumpControl
#check @CriticalGeometry.DF5.white_pair
#print axioms CriticalGeometry.DF5.white_pair
#check @CriticalGeometry.DF5.jump_pair
#print axioms CriticalGeometry.DF5.jump_pair
