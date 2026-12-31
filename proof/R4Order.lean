import L08Weak.CMWhiteWeakResult
import L08Weak.CMStableWeakResult
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Unified
open scoped NNReal ENNReal BoundedContinuousFunction
open SHEClosed.Actual SHEClosed.Actual.Tight Unified.Local16 Unified.Local17
namespace DotCM.Fields
open DotCM.Mix Unified.Theory15.AfterCut
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {a γ : ℝ} {X Y Z : Paths.Process Ω} {u v : Paths.Field Ω}

abbrev State := FiniteMeasure ℝ

def excess (x y : State) : State :=
  ⟨y.toMeasure - x.toMeasure,⟨lt_of_le_of_lt (Measure.sub_le univ) (measure_lt_top _ _)⟩⟩

theorem excess_add {x y : State} (h : x.toMeasure ≤ y.toMeasure) :
    (excess x y).toMeasure + x.toMeasure = y.toMeasure :=
  Measure.sub_add_cancel_of_le h

theorem excess_test {x y : State} (h : x.toMeasure ≤ y.toMeasure) (f : ℝ →ᵇ ℝ) :
    (∫ z, f z ∂(excess x y).toMeasure) =
      (∫ z, f z ∂y.toMeasure) - (∫ z, f z ∂x.toMeasure) := by
  have hi (μ : State) : Integrable f μ.toMeasure :=
    (integrable_const ‖f‖).mono' f.continuous.aestronglyMeasurable (ae_of_all _ f.norm_coe_le_norm)
  exact eq_sub_iff_add_eq.mpr (by rw [← integral_add_measure (hi (excess x y)) (hi x),excess_add h])

theorem excess_limit {ι : Type*} {l : Filter ι} {x y : ι → State} {p q : State}
    (hx : Tendsto x l (𝓝 p)) (hy : Tendsto y l (𝓝 q))
    (ho : ∀ i, (x i).toMeasure ≤ (y i).toMeasure) :
    Tendsto (fun i => excess (x i) (y i)) l (𝓝 (excess p q)) := by
  by_cases hl : l = ⊥
  · simp [hl]
  letI : l.NeBot := ⟨hl⟩
  have hp : p.toMeasure ≤ q.toMeasure :=
    Series.measure_order_closed.mem_of_tendsto (hx.prodMk_nhds hy) (Eventually.of_forall ho)
  apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  simp_rw [excess_test hp,excess_test (ho _)]
  exact (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hy f).sub
    (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hx f)

theorem excess_cad {x y : ℝ≥0 → State} (hx : IsCadlag x) (hy : IsCadlag y)
    (ho : ∀ t, (x t).toMeasure ≤ (y t).toMeasure) :
    IsCadlag (fun t => excess (x t) (y t)) :=
  ⟨fun t => excess_limit (hx.isRightContinuous t) (hy.isRightContinuous t) ho,
   fun t => ⟨_,excess_limit (hx.tendsto_nhdsLT_leftLim t) (hy.tendsto_nhdsLT_leftLim t) ho⟩⟩

theorem excess_left {x y : ℝ≥0 → State} (hx : IsCadlag x) (hy : IsCadlag y)
    (ho : ∀ t, (x t).toMeasure ≤ (y t).toMeasure) {t : ℝ≥0} (ht : 0 < t) :
    Function.leftLim (fun v => excess (x v) (y v)) t =
      excess (x.leftLim t) (y.leftLim t) ∧
    (x.leftLim t).toMeasure ≤ (y.leftLim t).toMeasure := by
  letI : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
  have h := hx.tendsto_nhdsLT_leftLim t
  have h' := hy.tendsto_nhdsLT_leftLim t
  exact ⟨tendsto_nhds_unique ((excess_cad hx hy ho).tendsto_nhdsLT_leftLim t)
    (excess_limit h h' ho),Series.measure_order_closed.mem_of_tendsto
      (h.prodMk_nhds h') (Eventually.of_forall ho)⟩

end DotCM.Fields
#check @DotCM.Fields.excess_add
#print axioms DotCM.Fields.excess_add
#check @DotCM.Fields.excess_test
#print axioms DotCM.Fields.excess_test
#check @DotCM.Fields.excess_limit
#print axioms DotCM.Fields.excess_limit
#check @DotCM.Fields.excess_cad
#print axioms DotCM.Fields.excess_cad
#check @DotCM.Fields.excess_left
#print axioms DotCM.Fields.excess_left
