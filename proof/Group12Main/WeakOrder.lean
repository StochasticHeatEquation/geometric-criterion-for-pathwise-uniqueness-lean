import Group12Main.ExcessUnit
import Mathlib.MeasureTheory.Integral.Regular

/- A weak limit of ordered finite measures is ordered. Subtraction is
   continuous on these ordered pairs in the weak measure topology. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open Unified Unified.Shift Unified.Resolve Unified.Local18 Unified.Local17.Physical
open SHEClosed.Actual.Regularity
open scoped NNReal ENNReal BoundedContinuousFunction
namespace SHEUnified.Group12.Increment

theorem ordered_limit {ι : Type*} {l : Filter ι} [l.NeBot] {X U : ι → FM} {x u : FM}
    (hx : Tendsto X l (𝓝 x)) (hu : Tendsto U l (𝓝 u))
    (le : ∀ t, (U t).toMeasure ≤ (X t).toMeasure) : u.toMeasure ≤ x.toMeasure := by
  refine Measure.le_iff.mpr fun S _ => ?_
  rw [S.measure_eq_iInf_isOpen x.toMeasure]
  refine le_iInf fun G => le_iInf fun sub => le_iInf fun hg => (measure_mono sub).trans ?_
  rw [hg.measure_eq_biSup_integral_continuous u.toMeasure]
  simp only [iSup_le_iff]
  intro f hf supp lo hi
  let g : ℝ →ᵇ ℝ := ⟨⟨f,hf⟩,1,fun a b =>
    Real.dist_le_of_mem_Icc_01 ⟨lo a,hi a⟩ ⟨lo b,hi b⟩⟩
  have bound : (∫ a, f a ∂u.toMeasure) ≤ ∫ a, f a ∂x.toMeasure := by
    refine le_of_tendsto_of_tendsto
      (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hu g)
      (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hx g) ?_
    filter_upwards with t
    exact integral_mono_measure (le t) (.of_forall fun a => lo a) (g.integrable _)
  exact (ENNReal.ofReal_le_ofReal bound).trans
    (integral_le_measure (fun a _ => hi a) (fun a ha => (supp ha).le))

theorem tendsto_difference {ι : Type*} {l : Filter ι} {X U Z : ι → FM} {x u z : FM}
    (hx : Tendsto X l (𝓝 x)) (hu : Tendsto U l (𝓝 u))
    (split : ∀ t, X t = U t + Z t) (e : x = u + z) : Tendsto Z l (𝓝 z) := by
  refine FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f => ?_
  have eq (u z : FM) :
      (∫ a, f a ∂(u + z : FM).toMeasure) - (∫ a, f a ∂u.toMeasure) =
        ∫ a, f a ∂z.toMeasure := by
    rw [FiniteMeasure.toMeasure_add, integral_add_measure (f.integrable _) (f.integrable _),
      add_sub_cancel_left]
  have q := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hx f).sub
    (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hu f)
  rw [e,eq] at q
  exact q.congr fun t => by rw [split,eq]

theorem cadlag_difference {X U Z : ℝ≥0 → FM}
    (hx : IsCadlag X) (hu : IsCadlag U) (split : ∀ t, X t = U t + Z t) :
    IsCadlag Z := by
  refine ⟨fun t => tendsto_difference (hx.isRightContinuous t) (hu.isRightContinuous t)
    split (split t), fun t => ?_⟩
  by_cases bot : 𝓝[<] t = ⊥
  · exact ⟨0, by rw [bot]; exact tendsto_bot⟩
  haveI : (𝓝[<] t).NeBot := ⟨bot⟩
  obtain ⟨x,xl⟩ := hx.tendsto_nhdsLT t
  obtain ⟨u,ul⟩ := hu.tendsto_nhdsLT t
  have le := ordered_limit xl ul (fun r => by
    rw [split r,FiniteMeasure.toMeasure_add]
    exact fun _ => le_self_add)
  let z : FM := ⟨x.toMeasure - u.toMeasure, inferInstance⟩
  refine ⟨z,tendsto_difference xl ul split ?_⟩
  apply Subtype.ext
  change x.toMeasure = (u + z).toMeasure
  rw [FiniteMeasure.toMeasure_add,add_comm]
  exact (Measure.sub_add_cancel_of_le le).symm

theorem continuous_difference {X U Z : ℝ≥0 → FM}
    (hx : Continuous X) (hu : Continuous U) (split : ∀ t, X t = U t + Z t) :
    Continuous Z :=
  continuous_iff_continuousAt.mpr fun t => tendsto_difference (hx.tendsto t) (hu.tendsto t)
    split (split t)

theorem left_split {X U Z : ℝ≥0 → FM} (hx : IsCadlag X) (hu : IsCadlag U)
    (split : ∀ t, X t = U t + Z t) {t : ℝ≥0} (ht : 0 < t) :
    Function.leftLim X t = Function.leftLim U t + Function.leftLim Z t := by
  haveI : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
  have hz := cadlag_difference hx hu split
  exact tendsto_nhds_unique (hx.tendsto_nhdsLT_leftLim t)
    (((hu.tendsto_nhdsLT_leftLim t).add (hz.tendsto_nhdsLT_leftLim t)).congr
      (fun r => (split r).symm))

end SHEUnified.Group12.Increment
end
#print axioms SHEUnified.Group12.Increment.ordered_limit
#print axioms SHEUnified.Group12.Increment.cadlag_difference
#print axioms SHEUnified.Group12.Increment.left_split
