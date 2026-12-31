import Unified.Local17.PhysicalMoment
import Unified.Paths
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-! Link the physical read to one positive deterministic time of a power
solution. Only the a=0 instance of QuarterHeat.backwardHeat is used. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped Topology ENNReal NNReal

noncomputable section
namespace Unified.Local17.Physical

variable {Ω : Type*} [m : MeasurableSpace Ω] {p : Measure Ω} [IsProbabilityMeasure p]
    {X : Paths.Process Ω} {K : Law} {μ : FM} {b : ℝ}

theorem process_heatRead (hb : b ∈ Ioo (0:ℝ) 1) {F : Filtration ℝ≥0 m}
    (ini : ∀ᵐ w ∂p, X 0 w = μ)
    (mx : AEMeasurable (X (1-b).toNNReal) p)
    (law : p.map (X (1-b).toNNReal) = K (1-b).toNNReal μ)
    (mean : ∀ d r : ℝ, 0 < d → 0 < r →
      let f := fun w => HeatStart.evolve (X d.toNNReal w) r 0
      Integrable f p ∧ p[f | F 0] =ᵐ[p] fun w => HeatStart.evolve (X 0 w) (d+r) 0) :
    heatRead K b μ := by
  have hp := hb.1
  have hr : 0 < b*128 := by positivity
  have hm := moment_meas hr
  obtain ⟨i, e⟩ := mean (1-b) (b*128) (sub_pos.mpr hb.2) hr
  simp only [centered, show 1-b+b*128 = 1+127*b by ring] at i e
  unfold heatRead
  rw [← law, Measure.map_apply_of_aemeasurable mx MeasurableSet.univ,
    preimage_univ, measure_univ, integral_map mx hm.aestronglyMeasurable]
  refine ⟨rfl, (integrable_map_measure hm.aestronglyMeasurable mx).mpr i, ?_⟩
  rw [← integral_condExp (F.le 0), integral_congr_ae e]
  have a : (fun w => moment (X 0 w) (1+127*b)) =ᵐ[p] fun _ => moment μ (1+127*b) :=
    ini.mono fun _ h => by simp only [h]
  rw [integral_congr_ae a, integral_const, probReal_univ, one_smul]

end Unified.Local17.Physical
