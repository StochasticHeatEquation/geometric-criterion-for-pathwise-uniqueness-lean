import Unified.DotTakeover.G23Borel
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

noncomputable section
namespace G23.BorelLaws
open MeasureTheory Set MeasurableSpace
open scoped ENNReal

def cdf (μ : FiniteMeasure ℝ) (q : ℚ) : ℝ≥0∞ := μ.toMeasure (Iic (q:ℝ))

theorem cdf_measurable : Measurable cdf := by
  refine Measurable.of_eval (fun q => ?_)
  exact (Measure.measurable_coe measurableSet_Iic).comp
    (show Measurable (fun μ : FiniteMeasure ℝ => μ.toMeasure) from measurable_subtypeVal)

theorem cdf_injective : Function.Injective cdf := by
  intro μ ν h
  apply FiniteMeasure.toMeasure_injective
  apply Measure.ext_of_generateFrom_of_iUnion (⋃ a : ℚ, {Iic (a:ℝ)})
    (fun i : ℕ => Iic (i:ℝ))
    (BorelSpace.measurable_eq.trans Real.borel_eq_generateFrom_Iic_rat)
    Real.isPiSystem_Iic_rat
  · apply eq_univ_of_forall
    intro x
    obtain ⟨n,hn⟩ := exists_nat_ge x
    exact mem_iUnion.mpr ⟨n,hn⟩
  · intro i
    exact mem_iUnion.mpr ⟨(i:ℚ),by simp⟩
  · intro i
    exact measure_ne_top _ _
  · intro s hs
    obtain ⟨q,hq⟩ := mem_iUnion.mp hs
    rw [mem_singleton_iff.mp hq]
    exact congrFun h q

theorem separated : CountablySeparated (FiniteMeasure ℝ) := by
  have h : CountablySeparated (ℚ → ℝ≥0∞) := inferInstance
  rcases h with ⟨b,bc,bm,bs⟩
  refine ⟨⟨(fun t => cdf ⁻¹' t) '' b,bc.image _,?_,?_⟩⟩
  · rintro _ ⟨t,ht,rfl⟩
    exact cdf_measurable (bm t ht)
  · intro μ _ ν _ agree
    apply cdf_injective
    exact bs _ trivial _ trivial fun t ht => agree _ ⟨t,ht,rfl⟩

theorem weak_separated
    (le : (inferInstance : MeasurableSpace (FiniteMeasure ℝ)) ≤ borel (FiniteMeasure ℝ)) :
    @MeasurableSpace.CountablySeparated (FiniteMeasure ℝ) (borel (FiniteMeasure ℝ)) := by
  letI := separated
  exact CountablySeparated.mono le

#print axioms cdf_measurable
#print axioms cdf_injective
#print axioms separated
#print axioms weak_separated
end G23.BorelLaws
