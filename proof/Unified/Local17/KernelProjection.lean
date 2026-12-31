import Unified.Local17.DropMartingale
/- 24c8b2aa KernelMean and QuarterHeat, restricted to the tests used by HeatDescent. -/
import Unified.RebaseLaw

/- The original state-only marginal problem is left to Foundation.
The transfer below only needs its event-wise transition identity at
constant stopping times. It applies to unbounded Bochner integrable
observables, including the product of two zoom observables. -/
open MeasureTheory Set Filter Unified SheTheorem
  ProbabilityTheory
open scoped Topology NNReal ENNReal
namespace Unified.Local17.Bands

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {K : Kernel (FiniteMeasure ℝ) (FiniteMeasure ℝ)} {X : Paths.Process Ω}
    {f : FiniteMeasure ℝ → ℝ} {s t : ℝ≥0} {h q k C : ℝ}

theorem eventProjection (ad : Adapted F X) (tr : Shift.Transition P F X t K)
    (mf : Measurable f) (i : Integrable (fun w => f (X (s+t) w)) P)
    {E : Set Ω} (me : MeasurableSet[F s] E) :
    IntegrableOn (fun w => ∫ ν, f ν ∂K (X s w)) E P ∧
    (∫ w in E, ∫ ν, f ν ∂K (X s w) ∂P) = ∫ w in E, f (X (s+t) w) ∂P := by
  have a : Measurable (X s) := ad.measurable
  have b : Measurable (X (s+t)) := ad.measurable
  have e : (P.restrict E).map (X (s+t)) = ((P.restrict E).map (X s)).bind K :=
    tr (τ:=fun _ => s) (isStoppingTime_const F s) E (by
      rw [IsStoppingTime.measurableSpace_const]
      exact me)
  have j : Integrable f ((P.restrict E).map (X (s+t))) :=
    (integrable_map_measure mf.aestronglyMeasurable b.aemeasurable).mpr i.integrableOn
  let L := Kernel.const Unit ((P.restrict E).map (X s))
  have d : (K ∘ₖ L) () = (P.restrict E).map (X (s+t)) :=
    (Kernel.comp_apply K L ()).trans e.symm
  have j' : Integrable f ((K ∘ₖ L) ()) := d.symm ▸ j
  have k' : Integrable (fun μ => ∫ ν, f ν ∂K μ) ((P.restrict E).map (X s)) := j'.integral_comp
  refine ⟨k'.comp_measurable a,?_⟩
  have mm : StronglyMeasurable (fun μ => ∫ ν, f ν ∂K μ) := mf.stronglyMeasurable.integral_kernel
  rw [← integral_map a.aemeasurable mm.aestronglyMeasurable,
    ← integral_map b.aemeasurable mf.aestronglyMeasurable,← d,Kernel.integral_comp j']
  rfl

theorem kernelProjection [IsProbabilityMeasure P] (ad : Adapted F X)
    (tr : Shift.Transition P F X t K)
    (mf : Measurable f) (i : Integrable (fun w => f (X (s+t) w)) P) :
    P[fun w => f (X (s+t) w) | F s] =ᵐ[P] fun w => ∫ ν, f ν ∂K (X s w) := by
  have mm : StronglyMeasurable (fun μ => ∫ ν, f ν ∂K μ) := mf.stronglyMeasurable.integral_kernel
  exact (ae_eq_condExp_of_forall_setIntegral_eq (F.le _) i
    (fun _ me _ => (eventProjection ad tr mf i me).1)
    (fun _ me _ => (eventProjection ad tr mf i me).2) (mm.comp_measurable (ad s)).aestronglyMeasurable).symm

variable [IsProbabilityMeasure P] {E : Set Ω} {B : ℝ}

theorem testUpper {t : ℝ≥0} {f : Ω → ℝ} (i : Integrable f P)
    (ms : MeasurableSet[F t] E) (h : ∀ᵐ w ∂P, w ∈ E → P[f | F t] w ≤ B) :
    (∫ w in E, f w ∂P) ≤ B * P.real E := by
  rw [← setIntegral_condExp (F.le t) i ms,mul_comm,← smul_eq_mul,← setIntegral_const]
  exact integral_mono_ae integrable_condExp.integrableOn (integrable_const _)
    ((ae_restrict_iff' (F.le t _ ms)).mpr h)

end Unified.Local17.Bands

#check Unified.Local17.Bands.eventProjection
#print axioms Unified.Local17.Bands.eventProjection
#check Unified.Local17.Bands.kernelProjection
#print axioms Unified.Local17.Bands.kernelProjection
#check Unified.Local17.Bands.testUpper
#print axioms Unified.Local17.Bands.testUpper
