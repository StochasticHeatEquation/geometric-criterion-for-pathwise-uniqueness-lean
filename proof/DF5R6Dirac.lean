import DF5Return
import Unified.Local17.Cover11Weights
import Unified.Local17.PhysicalHalf

/-! Exact identity of the physical Dirac probe and the return test. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified CriticalGeometry
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local19
open Unified.Local17 Unified.Local17.Physical
open CriticalGeometry.DF5
set_option maxHeartbeats 780000

universe w z
variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {K : Law} {k α γ h c C ρ : ℝ}


def readDirac (K : Law) (k h : ℝ) :=
  act (full K k h) (restoreZero 0 J) (Cover11.translated 0)

def probeTwoSided (K : Law) (k ρ c C : ℝ) : Prop :=
  ∀ h : ℝ, 0 < h → h ≤ 1 → c*h^ρ ≤ readDirac K k h ∧ readDirac K k h ≤ C*h^ρ

def returnValue (X : Paths.Process Ω) (k h : ℝ) (ω : Ω) :=
  returnTest (h^(-k) * HeatStart.evolve (X (1-h).toNNReal ω) h 0)

theorem zero_J : restoreZero 0 J = CriticalGeometry.DF5.probe := by
  funext μ
  by_cases hm : μ = 0
  · subst μ
    rw [restoreZero_zero]
    unfold CriticalGeometry.DF5.probe returnTest
    simp
  rw [restoreZero,dite_eq_left hm]
  rfl

theorem dirac_eq : Cover11.translated 0 = point := by
  unfold Cover11.translated point
  simp only [neg_zero]
  rfl

theorem dirac_probe_eq (K : Law) (k h : ℝ) :
    readDirac K k h = unitQ K k h CriticalGeometry.DF5.probe point := by
  have m₁ := moment_meas (by norm_num : (0:ℝ)<1)
  have mf : Measurable CriticalGeometry.DF5.probe :=
    m₁.mul (Real.measurable_exp.comp m₁.neg)
  rw [readDirac,zero_J,dirac_eq,full_read mf]
  rfl

theorem return_int (px : Paths.PathData P F α point X u) (hh : 0 < h) (k : ℝ) :
    Integrable (returnValue X k h) P := by
  have hm : Measurable (returnValue X k h) :=
    (continuousReturn hh k).2.comp ((px.adapted _).mono (F.le _) le_rfl)
  refine (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable ?_
  filter_upwards with ω
  let y := h^(-k) * HeatStart.evolve (X (1-h).toNNReal ω) h 0
  have hy : 0 ≤ y := mul_nonneg (Real.rpow_nonneg hh.le _)
    (integral_nonneg (fun _ => heatKernel_nonneg _ _))
  change ‖y * Real.exp (-y)‖ ≤ 1
  rw [Real.norm_of_nonneg (mul_nonneg hy (Real.exp_pos _).le),Real.exp_neg,← div_eq_mul_inv,
    div_le_one (Real.exp_pos _)]
  linarith [Real.add_one_le_exp y]

theorem weak_dirac_probe_rate (px : Paths.PathData P F α point X u)
    (law : ∀ t, P.map (X t) = K t point) (hh : 0 < h) (k : ℝ) :
    Integrable (returnValue X k h) P ∧
    (∫ ω, returnValue X k h ω ∂P) = readDirac K k h := by
  refine ⟨return_int px hh k,?_⟩
  rw [dirac_probe_eq,probe_eq,← law]
  simp only [zoomReturn _ hh]
  have mx : Measurable (X (1-h).toNNReal) := (px.adapted _).mono (F.le _) le_rfl
  rw [integral_map mx.aemeasurable (continuousReturn hh k).2.aestronglyMeasurable]
  rfl

end Unified.Local19

#check @Unified.Local19.zero_J
#print axioms Unified.Local19.zero_J
#check @Unified.Local19.dirac_eq
#print axioms Unified.Local19.dirac_eq
#check @Unified.Local19.dirac_probe_eq
#print axioms Unified.Local19.dirac_probe_eq
#check @Unified.Local19.return_int
#print axioms Unified.Local19.return_int
#check @Unified.Local19.weak_dirac_probe_rate
#print axioms Unified.Local19.weak_dirac_probe_rate
