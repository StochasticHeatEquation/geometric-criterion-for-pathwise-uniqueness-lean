import Unified.Local17.DriverHeat
import Unified.Local17.UnitMean
import Unified.ResolveSemigroup

/-! Unit terminal first moments and semigroups for the original drivers.
Only centering of the indicated noise integrals at time one is used.
No shifted conditioning or preassigned state-only marginal is assumed. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped Topology ENNReal NNReal

noncomputable section
namespace Unified.Local17.Physical

universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {γ : ℝ} {μ : FM} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {W : WhiteNoise P F} {a : Stable.Index} {D : Stable.MarkedPRM a P F}

def unitTest (d : ℝ) := Mild.onTime 1 (MildKernel.φ (1+d) 0)

def whiteCenter (W : WhiteNoise P F) (γ : ℝ) (u : Paths.Field Ω) : Prop :=
  ∀ d : ℝ, 0 < d → ∀ (h : PredictableField F (Gaussian.integrand γ u (unitTest d)))
    (l : LocallySquareIntegrable P (Gaussian.integrand γ u (unitTest d))),
    Integrable (localIntegral W h l 1) P ∧ (∫ ω, localIntegral W h l 1 ω ∂P) = 0

def jumpCenter (D : Stable.MarkedPRM a P F) (γ : ℝ) (u : Paths.Field Ω) : Prop :=
  ∀ d : ℝ, 0 < d → ∀ I, Stable.Compensated D (Stable.timeMarkField γ u (unitTest d)) I →
    Integrable (I 1) P ∧ (∫ ω, I 1 ω ∂P) = 0

def unitState (K : Law) (μ : FM) : Prop :=
  K 0 μ = Measure.dirac μ ∧ (∀ t s, K (t+s) μ = (K t μ).bind (K s)) ∧
  ∀ d : ℝ, 0 < d → meanAt K μ 1 d

theorem mean_noise {K : Law} {d : ℝ} {J : Ω → ℝ} (hd : 0 < d)
    (mX : Measurable (X 1)) (law : P.map (X 1) = K 1 μ)
    (rep : ∀ᵐ ω ∂P, HeatStart.evolve (X 1 ω) d 0 = HeatStart.evolve μ (1+d) 0 + J ω)
    (i : Integrable J P) (e : (∫ ω, J ω ∂P) = 0) : meanAt K μ 1 d := by
  simp only [centered] at rep
  have rep' : (fun ω => moment (X 1 ω) d) =ᵐ[P] fun ω => moment μ (1+d) + J ω := rep
  have mm := moment_meas hd
  unfold meanAt
  rw [← law,integrable_map_measure mm.aestronglyMeasurable mX.aemeasurable,
    integral_map mX.aemeasurable mm.aestronglyMeasurable,NNReal.coe_one]
  refine ⟨((integrable_const (moment μ (1+d))).add i).congr rep'.symm,?_⟩
  rw [integral_congr_ae rep',integral_add (integrable_const _) i,
    integral_const,probReal_univ,one_smul,e,add_zero]

theorem white_unit (sol : Gaussian.Solution W γ μ X u) (c : whiteCenter W γ u) :
    unitState (Shift.whiteKernel.{v} sol.admissible) μ := by
  have start := (Shift.white_start_iff.mp sol).2
  refine ⟨?_,Shift.white_chapman start,fun d hd => ?_⟩
  · rw [← Shift.white_from_state start,Measure.map_congr sol.paths.initial,
      Measure.map_const,measure_univ,one_smul]
  · obtain ⟨h,l,r⟩ := gaussian_read sol 1 hd 0
    simp only [NNReal.coe_one] at h l r
    obtain ⟨i,e⟩ := c d hd h l
    refine mean_noise (X := X) (J := fun ω => Real.sqrt 2 * localIntegral W h l 1 ω) hd
      sol.paths.adapted.measurable (Shift.white_from_state start 1) r (i.const_mul _) ?_
    rw [integral_const_mul]
    exact (congrArg (fun x => Real.sqrt 2 * x) e).trans (mul_zero _)

theorem jump_unit (sol : Stable.LocalSolution D γ μ X u) (c : jumpCenter D γ u) :
    unitState (Shift.jumpKernel.{v} (b:=a) sol.admissible) μ := by
  have start := (Shift.jump_start_iff.mp sol).2
  refine ⟨?_,Shift.jump_chapman start,fun d hd => ?_⟩
  · rw [← Shift.jump_from_state start,Measure.map_congr sol.paths.initial,
      Measure.map_const,measure_univ,one_smul]
  · obtain ⟨I,h,r⟩ := stable_read sol 1 hd 0
    simp only [NNReal.coe_one] at h r
    obtain ⟨i,e⟩ := c d hd I h
    exact mean_noise (X := X) hd sol.paths.adapted.measurable
      (Shift.jump_from_state start 1) r i e

end Unified.Local17.Physical

#check Unified.Local17.Physical.unitTest
#print axioms Unified.Local17.Physical.unitTest
#check Unified.Local17.Physical.whiteCenter
#print axioms Unified.Local17.Physical.whiteCenter
#check Unified.Local17.Physical.jumpCenter
#print axioms Unified.Local17.Physical.jumpCenter
#check Unified.Local17.Physical.unitState
#print axioms Unified.Local17.Physical.unitState
#check Unified.Local17.Physical.mean_noise
#print axioms Unified.Local17.Physical.mean_noise
#check Unified.Local17.Physical.white_unit
#print axioms Unified.Local17.Physical.white_unit
#check Unified.Local17.Physical.jump_unit
#print axioms Unified.Local17.Physical.jump_unit
