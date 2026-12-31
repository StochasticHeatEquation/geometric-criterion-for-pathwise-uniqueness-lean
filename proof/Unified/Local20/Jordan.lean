import Unified.Local20.InitialHeat
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan

/-! The two initial fields in the signed witness are the Jordan parts.
Their sum gives exactly the heat kernel integrated against total variation. -/
open MeasureTheory Set SheTheorem
open scoped ENNReal
noncomputable section
namespace Unified.Local20

def posStart (σ : SignedMeasure ℝ) : FiniteMeasure ℝ :=
  ⟨σ.toJordanDecomposition.posPart, inferInstance⟩

def negStart (σ : SignedMeasure ℝ) : FiniteMeasure ℝ :=
  ⟨σ.toJordanDecomposition.negPart, inferInstance⟩

theorem jordan_heat (σ : SignedMeasure ℝ) (t x : ℝ) :
    HeatStart.evolve (posStart σ) t x + HeatStart.evolve (negStart σ) t x =
    ∫ y, heatKernel t (x-y) ∂σ.totalVariation := by
  by_cases ht : 0 < t
  · exact (integral_add_measure (HeatStart.slice_integrable (posStart σ) ht x)
      (HeatStart.slice_integrable (negStart σ) ht x)).symm
  · simp [HeatStart.evolve, heatKernel,ht]

theorem jordan_eval (σ : SignedMeasure ℝ) {A : Set ℝ} (hA : MeasurableSet A) :
    ((posStart σ : Measure ℝ).real A = (σ.totalVariation.real A + σ A) / 2) ∧
    ((negStart σ : Measure ℝ).real A = (σ.totalVariation.real A - σ A) / 2) := by
  have he : σ A = (posStart σ : Measure ℝ).real A - (negStart σ : Measure ℝ).real A := by
    calc
      _ = σ.toJordanDecomposition.toSignedMeasure A := by rw [SignedMeasure.toSignedMeasure_toJordanDecomposition]
      _ = _ := Measure.toSignedMeasure_sub_apply hA
  have ht : σ.totalVariation.real A =
      (posStart σ : Measure ℝ).real A + (negStart σ : Measure ℝ).real A := by
    change ((posStart σ : Measure ℝ) + (negStart σ : Measure ℝ)).real A = _
    rw [measureReal_def, add_apply, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    rfl
  rw [ht,he]
  constructor <;> ring

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    {P : Measure Ω} {σ : Ω → SignedMeasure ℝ}

omit m in
theorem jordan_meas (ht : Measurable[m₀] (fun ω => (σ ω).totalVariation))
    (he : ∀ A : Set ℝ, MeasurableSet A → Measurable[m₀] (fun ω => σ ω A)) :
    Measurable[m₀] (fun ω => posStart (σ ω)) ∧ Measurable[m₀] (fun ω => negStart (σ ω)) := by
  let : MeasurableSpace Ω := m₀
  have hpos : Measurable (fun ω => (posStart (σ ω) : Measure ℝ)) := by
    apply Measure.measurable_of_measurable_coe
    intro A hA
    have hv := (((Measure.measurable_coe hA).comp ht).ennreal_toReal.add (he A hA)).div_const 2
    convert hv.ennreal_ofReal using 1
    funext ω
    change _ = ENNReal.ofReal (((σ ω).totalVariation.real A + σ ω A) / 2)
    rw [← (jordan_eval _ hA).1,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hneg : Measurable (fun ω => (negStart (σ ω) : Measure ℝ)) := by
    apply Measure.measurable_of_measurable_coe
    intro A hA
    have hv := (((Measure.measurable_coe hA).comp ht).ennreal_toReal.sub (he A hA)).div_const 2
    convert hv.ennreal_ofReal using 1
    funext ω
    change _ = ENNReal.ofReal (((σ ω).totalVariation.real A - σ ω A) / 2)
    rw [← (jordan_eval _ hA).2,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact ⟨hpos.subtype_mk,hneg.subtype_mk⟩

theorem jordan_mass (hi : Integrable (fun ω => (σ ω).totalVariation.real univ) P)
    (he : ∀ A : Set ℝ, MeasurableSet A → Measurable (fun ω => σ ω A)) :
    Integrable (fun ω => ((posStart (σ ω)).mass : ℝ)) P ∧
    Integrable (fun ω => ((negStart (σ ω)).mass : ℝ)) P := by
  have hm : Integrable (fun ω => σ ω univ) P := by
    refine hi.mono' (he _ MeasurableSet.univ).aestronglyMeasurable ?_
    filter_upwards with ω
    obtain ⟨hp,hn⟩ := jordan_eval (σ ω) MeasurableSet.univ
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith [measureReal_nonneg (μ := (posStart (σ ω) : Measure ℝ)) (s := univ),
      measureReal_nonneg (μ := (negStart (σ ω) : Measure ℝ)) (s := univ)]
  constructor
  · refine ((hi.add hm).div_const 2).congr (ae_of_all _ fun ω => ?_)
    simpa only [Pi.add_apply, measureReal_def, ← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal] using
      (jordan_eval (σ ω) MeasurableSet.univ).1.symm
  · refine ((hi.sub hm).div_const 2).congr (ae_of_all _ fun ω => ?_)
    simpa only [Pi.sub_apply, measureReal_def, ← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal] using
      (jordan_eval (σ ω) MeasurableSet.univ).2.symm

end Unified.Local20

#check Unified.Local20.jordan_heat
#print axioms Unified.Local20.jordan_heat
#print axioms Unified.Local20.jordan_eval
#print axioms Unified.Local20.jordan_meas
#print axioms Unified.Local20.jordan_mass
