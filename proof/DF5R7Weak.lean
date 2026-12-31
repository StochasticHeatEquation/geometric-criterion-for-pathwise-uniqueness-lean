import DF5R7Section
import FirstInputs
import Unified.Theory15.UniformOrbit

/-! Original conditional-section estimates for a fixed pair of weak
solutions. Neither an all-pairs uniform estimate nor any coupling law
is an additional premise for this step. -/
open MeasureTheory Set Filter Unified SheTheorem ProbabilityTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace CriticalGeometry.DF5
open SHEClosed.Actual.Regularity
set_option maxHeartbeats 950000

universe w z r
variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {μ : FiniteMeasure ℝ} {X Y : Paths.Process Ω}
    {u v : Paths.Field Ω} {α γ k h s ρ σ : ℝ} {Φ : FiniteMeasure ℝ → ℝ}
    {E R : ℕ → ℝ → ℝ → Ω → ℝ}


variable [F.IsRightContinuous] [F.IsComplete P]

theorem white_integrated_sections {W : WhiteNoise P F} (hμ : μ ≠ 0)
    (hx : Gaussian.WeakSolution W γ μ X u) (hy : Gaussian.WeakSolution W γ μ Y v)
    (hg : 1/2 ≤ γ ∧ γ < 1)
    (spec : OneWidth (Shift.whiteKernel.{z} hg) (SHEClosed.Joint.scaling 2 γ) ρ Φ)
    (bound : localInput P F Φ X Y (SHEClosed.Joint.scaling 2 γ) ρ
      (sectionError P F X Y u v (SHEClosed.Joint.scaling 2 γ))) :
    Small P (sectionError P F X Y u v (SHEClosed.Joint.scaling 2 γ)) ρ := by
  rw [← Theory15.white_universe.{w,z} hg] at spec
  have px := (gaussian_iff hμ).mpr hx
  have py := (gaussian_iff hμ).mpr hy
  exact section_integration px.paths py.paths spec.meas spec.dom
    (white_marginal px spec) (white_marginal py spec) bound

theorem jump_integrated_sections {a : Stable.Index} {D : Stable.MarkedPRM a P F} (hμ : μ ≠ 0)
    (hx : Stable.LocalWeakSolution D γ μ X u) (hy : Stable.LocalWeakSolution D γ μ Y v)
    (hg : 1/a.val ≤ γ ∧ γ < 1)
    (spec : OneWidth (Shift.jumpKernel.{z} (b:=a) hg) (SHEClosed.Joint.scaling a.val γ) ρ Φ)
    (bound : localInput P F Φ X Y (SHEClosed.Joint.scaling a.val γ) ρ
      (sectionError P F X Y u v (SHEClosed.Joint.scaling a.val γ))) :
    Small P (sectionError P F X Y u v (SHEClosed.Joint.scaling a.val γ)) ρ := by
  rw [← Theory15.jump_universe.{w,z} (b:=a) hg] at spec
  have px := (stable_iff hμ).mpr hx
  have py := (stable_iff hμ).mpr hy
  exact section_integration px.paths py.paths spec.meas spec.dom
    (jump_marginal px spec) (jump_marginal py spec) bound

theorem white_critical_pair {W : WhiteNoise P F} (hμ : μ ≠ 0)
    (hx : Gaussian.WeakSolution W γ μ X u) (hy : Gaussian.WeakSolution W γ μ Y v)
    (rate : 1 ≤ SHEClosed.Joint.scaling 2 γ + ρ)
    (hi : Small P (sectionError P F X Y u v (SHEClosed.Joint.scaling 2 γ)) ρ) :
    ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω := by
  obtain ⟨mx,vx⟩ := gaussianMassVariation hx
  obtain ⟨my,vy⟩ := gaussianMassVariation hy
  exact section_collapse ((gaussian_iff hμ).mpr hx).paths
    ((gaussian_iff hμ).mpr hy).paths mx my vx vy rate hi

theorem jump_critical_pair {a : Stable.Index} {D : Stable.MarkedPRM a P F} (hμ : μ ≠ 0)
    (hx : Stable.LocalWeakSolution D γ μ X u) (hy : Stable.LocalWeakSolution D γ μ Y v)
    (rate : 1 ≤ SHEClosed.Joint.scaling a.val γ + ρ)
    (hi : Small P (sectionError P F X Y u v (SHEClosed.Joint.scaling a.val γ)) ρ) :
    ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω := by
  obtain ⟨mx,vx⟩ := stableMassVariation hx
  obtain ⟨my,vy⟩ := stableMassVariation hy
  exact section_collapse ((stable_iff hμ).mpr hx).paths
    ((stable_iff hμ).mpr hy).paths mx my vx vy rate hi

end CriticalGeometry.DF5

#check @CriticalGeometry.DF5.white_integrated_sections
#print axioms CriticalGeometry.DF5.white_integrated_sections
#check @CriticalGeometry.DF5.jump_integrated_sections
#print axioms CriticalGeometry.DF5.jump_integrated_sections
#check @CriticalGeometry.DF5.white_critical_pair
#print axioms CriticalGeometry.DF5.white_critical_pair
#check @CriticalGeometry.DF5.jump_critical_pair
#print axioms CriticalGeometry.DF5.jump_critical_pair
