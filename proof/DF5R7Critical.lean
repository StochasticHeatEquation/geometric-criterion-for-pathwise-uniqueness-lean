import DF5R7Weak
import DF5R7Point

/-! Critical uniqueness from the original integrated estimate.
The first two theorems need only that estimate at the exponent in the
threshold. The final two identify that exponent from actual Dirac data. -/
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


open Unified.Local19 Unified.Local17.Physical

def WhiteIntegrated (γ ρ : ℝ) : Prop :=
  ∀ μ : FiniteMeasure ℝ, μ ≠ 0 →
    ∀ {S : Type w} [mS : MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]
      {G : Filtration ℝ≥0 mS} [G.IsRightContinuous] [G.IsComplete Q] (W : WhiteNoise Q G)
      {A B : Paths.Process S} {f g : Paths.Field S},
      Gaussian.WeakSolution W γ μ A f → Gaussian.WeakSolution W γ μ B g →
        Small Q (sectionError Q G A B f g (SHEClosed.Joint.scaling 2 γ)) ρ

def JumpIntegrated (a : Stable.Index) (γ ρ : ℝ) : Prop :=
  ∀ μ : FiniteMeasure ℝ, μ ≠ 0 →
    ∀ {S : Type w} [mS : MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]
      {G : Filtration ℝ≥0 mS} [G.IsRightContinuous] [G.IsComplete Q] (D : Stable.MarkedPRM a Q G)
      {A B : Paths.Process S} {f g : Paths.Field S},
      Stable.LocalWeakSolution D γ μ A f → Stable.LocalWeakSolution D γ μ B g →
        Small Q (sectionError Q G A B f g (SHEClosed.Joint.scaling a.val γ)) ρ

theorem white_critical_integrated (hi : WhiteIntegrated.{w} γ ρ)
    (rate : 1 ≤ SHEClosed.Joint.scaling 2 γ + ρ) :
    ∀ μ : FiniteMeasure ℝ, μ ≠ 0 → Gaussian.PathwiseUnique.{w} γ μ := by
  intro ν hn S mS Q p G rg cg W A B f g hx hy
  exact white_critical_pair hn hx.weakSolution hy.weakSolution rate
    (hi ν hn W hx.weakSolution hy.weakSolution)

theorem jump_critical_integrated (a : Stable.Index) (hi : JumpIntegrated.{w} a γ ρ)
    (rate : 1 ≤ SHEClosed.Joint.scaling a.val γ + ρ) :
    ∀ μ : FiniteMeasure ℝ, μ ≠ 0 →
      Stable.SameNoise.{w} a γ μ true ∧ Stable.SameNoise.{w} a γ μ false := by
  intro ν hn
  suffices z : Stable.SameNoise.{w} a γ ν true from ⟨z,(Stable.sameNoise_iff a γ ν).mp z⟩
  intro S mS Q p G rg cg D A B f g hx hy
  simp only [ite_true] at hx hy
  exact jump_critical_pair hn hx.weakSolution hy.weakSolution rate
    (hi ν hn D hx.weakSolution hy.weakSolution)

theorem white_critical_return (hg : 1/2 ≤ γ ∧ γ < 1) (ret : WhiteReturn.{r} γ ρ)
    (p : diracRate (Shift.whiteKernel.{z} hg) (powerIndex 2 γ) σ)
    (hi : WhiteIntegrated.{w} γ σ)
    (rate : 1 ≤ SHEClosed.Joint.scaling 2 γ + ρ) :
    ∀ μ : FiniteMeasure ℝ, μ ≠ 0 → Gaussian.PathwiseUnique.{w} γ μ := by
  rw [dirac_unique ((white_iff_dirac.{r,z} hg).mp ret) p] at rate
  exact white_critical_integrated hi rate

theorem jump_critical_return (a : Stable.Index) (hg : 1/a.val ≤ γ ∧ γ < 1)
    (ret : JumpReturn.{r} a γ ρ)
    (p : diracRate (Shift.jumpKernel.{z} (b:=a) hg) (powerIndex a.val γ) σ)
    (hi : JumpIntegrated.{w} a γ σ)
    (rate : 1 ≤ SHEClosed.Joint.scaling a.val γ + ρ) :
    ∀ μ : FiniteMeasure ℝ, μ ≠ 0 →
      Stable.SameNoise.{w} a γ μ true ∧ Stable.SameNoise.{w} a γ μ false := by
  rw [dirac_unique ((jump_iff_dirac.{r,z} a hg).mp ret) p] at rate
  exact jump_critical_integrated a hi rate

end CriticalGeometry.DF5

#check @CriticalGeometry.DF5.WhiteIntegrated
#print axioms CriticalGeometry.DF5.WhiteIntegrated
#check @CriticalGeometry.DF5.JumpIntegrated
#print axioms CriticalGeometry.DF5.JumpIntegrated
#check @CriticalGeometry.DF5.white_critical_integrated
#print axioms CriticalGeometry.DF5.white_critical_integrated
#check @CriticalGeometry.DF5.jump_critical_integrated
#print axioms CriticalGeometry.DF5.jump_critical_integrated
#check @CriticalGeometry.DF5.white_critical_return
#print axioms CriticalGeometry.DF5.white_critical_return
#check @CriticalGeometry.DF5.jump_critical_return
#print axioms CriticalGeometry.DF5.jump_critical_return
