module

public import SHEClosed.Conditional.WeakPaths

/-! Measurability in the path-recovery argument of r1986.
Mathlib uses the evaluation σ-algebra on finite measures. We reach it by
approximating closed sets and using the continuous inverse on the range
of the dense coordinates. -/

@[expose] public section
open MeasureTheory Set Filter TopologicalSpace
open scoped NNReal CompactlySupported Topology ENNReal
namespace SHEClosed.Conditional
noncomputable section

/-- Weakly continuous families are measurable for the evaluation σ-algebra. -/
theorem measurable_weak_map {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {X : E → FiniteMeasure ℝ} (h : Continuous X) :
    Measurable X := by
  have hs (s : Set ℝ) (hₛ : IsClosed s) : Measurable fun e => (X e).toMeasure s := by
    apply measurable_of_tendsto_metrizable
      (f := fun n e => ∫⁻ x, (hₛ.apprSeq n x : ℝ≥0∞) ∂(X e))
    · exact fun n => ((FiniteMeasure.continuous_lintegral_boundedContinuousFunction
        (hₛ.apprSeq n)).comp h).measurable
    · exact tendsto_pi_nhds.mpr fun e =>
        HasOuterApproxClosed.tendsto_lintegral_apprSeq hₛ (X e).toMeasure
  have hm : Measurable (fun e => (X e).toMeasure) :=
    Measurable.measure_of_isPiSystem
      (by rw [BorelSpace.measurable_eq (α := ℝ), borel_eq_generateFrom_isClosed])
      isPiSystem_isClosed hs (hs univ isClosed_univ)
  exact hm.subtype_mk (h := fun e => (X e).2)


/-- Countably many measurable scalar pairings and measurable mass suffice.
In particular, the domain can carry the σ-algebra at a fixed filtration time. -/
theorem measurable_of_dense_tests {ι Ω : Type*} [Countable ι] [MeasurableSpace Ω]
    {F : ι → C_c(ℝ, ℝ)}
    (hd : DenseTests F) (X : Ω → FiniteMeasure ℝ)
    (hm : Measurable (fun ω => (X ω).toMeasure.real univ))
    (hy : ∀ i, Measurable fun ω => ∫ y, F i y ∂(X ω)) : Measurable X := by
  let C (ω : Ω) : ℝ × (ι → ℝ) :=
    ((X ω).toMeasure.real univ, fun i => ∫ y, F i y ∂(X ω))
  have hc : Measurable C := hm.prodMk (Measurable.of_eval hy)
  have hsub : Measurable (rangeFactorization C) := hc.subtype_mk
  let R : range C → Ω := Function.surjInv rangeFactorization_surjective
  let Z (p : range C) := X (R p)
  have hR (p : range C) : C (R p) = p.val :=
    congrArg Subtype.val (Function.surjInv_eq rangeFactorization_surjective p)
  have hm' : (fun p => (Z p).toMeasure.real univ) = fun p : range C => p.val.1 :=
    funext fun p => congrArg Prod.fst (hR p)
  have hy' (i : ι) : (fun p => ∫ y, F i y ∂(Z p)) = fun p : range C => p.val.2 i :=
    funext fun p => congrArg (fun c => c.2 i) (hR p)
  have hz : Continuous Z := by
    apply continuous_iff_continuousAt.mpr
    intro p
    apply hd.tendsto_weak (μ := Z) (ν := Z p)
    · have hmc : Continuous (fun q => (Z q).toMeasure.real univ) := by
        rw [hm']
        exact continuous_subtypeVal.fst
      exact hmc.tendsto p
    · intro i
      have hyc : Continuous (fun q => ∫ y, F i y ∂(Z q)) := by
        rw [hy']
        exact (continuous_apply i).comp continuous_subtypeVal.snd
      exact hyc.tendsto p
  have he : Z ∘ rangeFactorization C = X := by
    funext ω
    apply hd.separates
    intro i
    exact congrFun (hy' i) (rangeFactorization C ω)
  exact he ▸ (measurable_weak_map hz).comp hsub

end
end SHEClosed.Conditional
