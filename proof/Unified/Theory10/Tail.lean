import Unified.Theory10.CapPatch
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory10
open Unified.Stable

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U) {M : ℝ} (hm : 0 < M)
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

/-- The deleted band has an absolutely integrable first moment even when its
second moment is infinite. This is a deterministic statement for each sample. -/
theorem tail_integral (a : Index) (T : ℝ≥0) (f : ℝ≥0 × ℝ → H)
    (hf : MemLp f 2 (timeSpace.restrict (Ioc 0 T ×ˢ U))) :
    let B := upperBand a T hu hb hm
    let Z := fun p : Point => p.2.2 • f (p.1,p.2.1)
    IntegrableOn Z B.carrier (intensity a) ∧
    (∫ p in B.carrier, Z p ∂intensity a) =
      (∫ z in Ioi M, z ∂marks a) • ∫ p in Ioc 0 T ×ˢ U, f p ∂timeSpace := by
  let μ := ((volume : Measure ℝ).comap ((↑) : ℝ≥0 → ℝ)).restrict (Ioc 0 T)
  let ν := (volume : Measure ℝ).restrict U
  let ρ := (marks a).restrict (Ioi M)
  let Z := fun p : Point => p.2.2 • f (p.1,p.2.1)
  have ht : ((volume : Measure ℝ).comap ((↑) : ℝ≥0 → ℝ)) (Ioc 0 T) < ∞ := by
    refine lt_of_le_of_lt (Measure.comap_apply_le _ _ measurableSet_Ioc.nullMeasurableSet) ?_
    refine lt_of_le_of_lt (measure_mono (t := Icc (0:ℝ) (T:ℝ)) ?_) isCompact_Icc.measure_lt_top
    rintro _ ⟨t,h,rfl⟩
    exact ⟨t.val_nonneg,show (t:ℝ) ≤ T from h.2⟩
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr ht.ne
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have e : timeSpace.restrict (Ioc 0 T ×ˢ U) = μ.prod ν := (Measure.prod_restrict _ _).symm
  have e' : (intensity a).restrict (upperBand a T hu hb hm).carrier = μ.prod (ν.prod ρ) := by
    unfold μ ν ρ
    rw [Measure.prod_restrict U,Measure.prod_restrict]
    rfl
  rw [e] at hf
  have hfi := hf.integrable one_le_two
  have hz : Integrable (fun z => z) ρ := large_first a hm
  have hp := measurePreserving_prodAssoc μ ν ρ
  have he := hp.integral_comp MeasurableEquiv.prodAssoc.measurableEmbedding Z
  change Integrable Z ((intensity a).restrict (upperBand a T hu hb hm).carrier) ∧
    (∫ p, Z p ∂(intensity a).restrict (upperBand a T hu hb hm).carrier) =
      (∫ z, z ∂ρ) • ∫ p, f p ∂timeSpace.restrict (Ioc 0 T ×ˢ U)
  rw [e,e']
  constructor
  · exact (hp.integrable_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding).mp
      (hz.smul_prod hfi).swap
  · rw [← he]
    exact (integral_prod_swap (μ := ρ) (ν := μ.prod ν)
      (fun p : ℝ × ℝ≥0 × ℝ => p.1 • f p.2)).trans (integral_prod_smul (fun z => z) f)

/-- The compensator has a minus sign on the event of no deleted marks. -/
theorem deleted_formula (T : ℝ≥0) (f : Ω → ℝ≥0 × ℝ → H)
    (hf : ∀ᵐ ω ∂P, MemLp (f ω) 2 (timeSpace.restrict (Ioc 0 T ×ˢ U))) :
    let B := upperBand a T hu hb hm
    ∀ᵐ ω ∂P[|absent D B],
      (∫ p in B.carrier, p.2.2 • f ω (p.1,p.2.1) ∂D.N ω) -
      (∫ p in B.carrier, p.2.2 • f ω (p.1,p.2.1) ∂intensity a) =
      -((∫ z in Ioi M, z ∂marks a) • ∫ p in Ioc 0 T ×ˢ U, f ω p ∂timeSpace) := by
  intro B
  have hac : P[|absent D B] ≪ P := cond_absolutelyContinuous
  filter_upwards [ae_cond_mem (μ := P) (absent_meas D B),hac.ae_le hf] with ω hω h
  have hzero : (D.N ω).restrict B.carrier = 0 := Measure.restrict_eq_zero.mpr hω
  rw [hzero, integral_zero_measure, zero_sub]
  exact congrArg Neg.neg (tail_integral hu hb hm a T (f ω) h).2

end Unified.Theory10
#print axioms Unified.Theory10.tail_integral
#print axioms Unified.Theory10.deleted_formula
