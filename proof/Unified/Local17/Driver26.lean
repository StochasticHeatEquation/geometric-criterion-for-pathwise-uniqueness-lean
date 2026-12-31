import Unified.Local17.CriticalScale

/-! At each start we use one centered family at time one and one
26th-power lower deviation bound of a noise integral at time 1-b. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped Topology ENNReal NNReal

noncomputable section
namespace Unified.Local17.Physical

universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {γ b : ℝ} {μ : FM} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {W : WhiteNoise P F} {a : Stable.Index} {D : Stable.MarkedPRM a P F}

def driverStart (K : Law) (b C : ℝ) (μ : FM) :=
  unitState K μ ∧ (1+moment μ 1)^26 * down K b μ ≤ C

theorem white26 {C : ℝ} (sol : Gaussian.Solution W γ μ X u)
    (hb : b ∈ Ioo (0:ℝ) 1) (c : whiteCenter W γ u)
    (tail : let T := (1-b).toNNReal
            let H := Gaussian.integrand γ u (Mild.onTime T (MildKernel.φ 1 0))
            ∀ (h : PredictableField F H) (l : LocallySquareIntegrable P H),
              (1+moment μ 1)^26 *
                P.real {ω | Real.sqrt 2 * localIntegral W h l T ω ≤ -(moment μ 1)/2} ≤ C) :
    driverStart (Shift.whiteKernel.{v} sol.admissible) b C μ := by
  refine ⟨white_unit sol c,?_⟩
  obtain ⟨h,l,e⟩ := white_down sol hb
  rw [e]
  exact tail h l

theorem jump26 {C : ℝ} (sol : Stable.LocalSolution D γ μ X u)
    (hb : b ∈ Ioo (0:ℝ) 1) (c : jumpCenter D γ u)
    (tail : let T := (1-b).toNNReal
            ∀ I, Stable.Compensated D (Stable.timeMarkField γ u
              (Mild.onTime T (MildKernel.φ 1 0))) I →
              (1+moment μ 1)^26 * P.real {ω | I T ω ≤ -(moment μ 1)/2} ≤ C) :
    driverStart (Shift.jumpKernel.{v} (b:=a) sol.admissible) b C μ := by
  refine ⟨jump_unit sol c,?_⟩
  obtain ⟨I,h,e⟩ := jump_down sol hb
  rw [e]
  exact tail I h

end Unified.Local17.Physical

#check Unified.Local17.Physical.driverStart
#print axioms Unified.Local17.Physical.driverStart
#check Unified.Local17.Physical.white26
#print axioms Unified.Local17.Physical.white26
#check Unified.Local17.Physical.jump26
#print axioms Unified.Local17.Physical.jump26
