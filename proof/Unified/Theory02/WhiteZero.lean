import Unified.Theory02.WhiteLift
import ZeroState

open Filter Set MeasureTheory Unified SheTheorem
open SHEClosed.Actual SHEClosed.Actual.Slice SHEClosed.Actual.Tight
open CriticalGeometry
open scoped NNReal Topology

noncomputable section
namespace Unified.Theory02.WhiteTerminal
universe v
variable {γ : ℝ} {t : ℝ≥0}
attribute [local instance] Slice.measure_borel Slice.measure_countable

/-- The existence input in Geometry is restricted to nonzero starts. -/
theorem existence (hγ : 1/2 ≤ γ ∧ γ < 1) : whiteExistence.{v} γ := by
  intro μ hμ
  obtain ⟨Ω,m,P,hP,F,hc,hr,W,X,u,h⟩ := gaussian_nonempty μ hμ hγ.1 hγ.2
  obtain ⟨S,l,Q,hQ,G,r,c,V,Y,z,hs,_⟩ := lift_start.{v} (Shift.white_start_iff.mp h).2
  exact ⟨S,l,Q,hQ,G,r,c,V,Y,z,Shift.white_start_iff.mpr ⟨hμ,hs⟩⟩

/-- A terminal witness supplies a noise even for initial measure zero.
Geometry's zero path on that noise evaluates the kernel at every delay. -/
theorem kernel_zero (hγ : 1/2 ≤ γ ∧ γ < 1) (t : ℝ≥0) :
    Shift.whiteKernel.{v} hγ t 0 = Measure.dirac 0 := by
  have hz : GaussianAt γ 0 1 (kernelLaw hγ 1 0) := (gaussianAt_iff hγ zero_lt_one).mpr rfl
  obtain ⟨Ω,m,P,hP,F,hc,hr,W,X,u,hw,hx,_,_⟩ := hz
  obtain ⟨S,l,Q,hQ,G,r,c,V,Y,z,_,_⟩ := lift_start.{v} (whiteStart hw hx)
  exact whiteStateZero V hγ t

theorem zero_limit (hγ : 1/2 ≤ γ ∧ γ < 1) (ht : 0 < t) :
    Tendsto (fun n : ℕ => gaussianLaw (madeDriver auxiliaryIndex) 0 hγ.1 hγ.2 ht
      (k:=n+2) (Nat.succ_pos _)) atTop (𝓝 (⟨Measure.dirac 0,inferInstance⟩ : Marginal)) := by
  have e : kernelLaw hγ t 0 = (⟨Measure.dirac 0,inferInstance⟩ : Marginal) :=
    ProbabilityMeasure.toMeasure_injective (kernel_zero.{0} hγ t)
  rw [← e]
  exact finite_limit 0 hγ ht

theorem output (hγ : 1/2 ≤ γ ∧ γ < 1) (t : ℝ≥0) :
    whiteOutput.{v} γ t (Shift.whiteKernel.{v} hγ t) :=
  whiteResolvedOutput hγ (existence hγ) t (kernel_zero hγ t)

end Unified.Theory02.WhiteTerminal
