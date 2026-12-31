import Unified.ResolveConditionNoise

open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Shift
namespace Condition

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {B : Set Ω} (hB : MeasurableSet[F 0] B) (hp : P B ≠ 0)

theorem pred :
    @Measurable (ℝ≥0 × B) (ℝ≥0 × Ω) (conditionedFiltration hB).predictable F.predictable
      (Prod.map id Subtype.val) := by
  apply measurable_iff_le_map.mpr
  apply measurableSpace_le_predictable_of_measurableSet
  · intro S hS
    exact measurableSet_predictable_singleton_bot_prod (conditioned_subtype hB 0 hS)
  · intro i S hS
    exact measurableSet_predictable_Ioi_prod (conditioned_subtype hB i hS)

theorem pred_prod {E : Type*} [MeasurableSpace E] :
    @Measurable ((ℝ≥0 × B) × E) ((ℝ≥0 × Ω) × E)
      ((conditionedFiltration hB).predictable.prod inferInstance)
      (F.predictable.prod inferInstance) (Prod.map (Prod.map id Subtype.val) id) :=
  (pred hB).prodMap measurable_id

theorem white_pred {H : ℝ≥0 → Ω → ℝ → ℝ} (h : PredictableField F H) :
    PredictableField (conditionedFiltration hB) (fun t ω => H t ω.val) :=
  Measurable.comp h (pred_prod hB)

theorem white_local {H : ℝ≥0 → Ω → ℝ → ℝ} (hl : LocallySquareIntegrable P H) :
    LocallySquareIntegrable (conditioned hB hp) (fun t ω => H t ω.val) :=
  fun t => conditioned_ae hB hp (hl t)

section Pull
variable {A C : Type*} [MeasurableSpace A] [MeasurableSpace C]
    {M N : Measure A} {R : Measure C} {c : ℝ≥0∞} {v : C → A}
    (hc : c ≠ ∞) (hn : N ≤ c • M) (hv : MeasurePreserving v R N)

def pull : Lp ℝ 2 M →L[ℝ] Lp ℝ 2 R :=
  (Lp.compMeasurePreservingₗᵢ ℝ v hv).toContinuousLinearMap.comp
    (Lp.LpToLpOfMeasureLeSMul hc hn)

theorem pull_ae (f : Lp ℝ 2 M) :
    (pull hc hn hv f : C → ℝ) =ᵐ[R] (fun x => f (v x)) := by
  exact (Lp.coeFn_compMeasurePreserving (Lp.LpToLpOfMeasureLeSMul hc hn f) hv).trans
    (hv.quasiMeasurePreserving.ae (Lp.coeFn_LpToLpOfMeasureLeSMul hc hn f))

theorem pull_class {f : A → ℝ} (hf : MemLp f 2 M) (hg : MemLp (f ∘ v) 2 R) :
    pull hc hn hv (hf.toLp f) = hg.toLp _ := by
  apply Lp.ext
  have he : (fun x => (hf.toLp f : A → ℝ) (v x)) =ᵐ[R] f ∘ v :=
    hv.quasiMeasurePreserving.ae ((Measure.absolutelyContinuous_of_le_smul hn).ae_eq hf.coeFn_toLp)
  exact (pull_ae hc hn hv _).trans (he.trans hg.coeFn_toLp.symm)
end Pull

open Transport (μ)

def grid (a : GridRep P F) : GridRep (conditioned hB hp) (conditionedFiltration hB) where
  count := a.count
  grid := a.grid
  data i :=
    { count := (a.data i).count
      cell := (a.data i).cell
      coeff := fun k ω => (a.data i).coeff k ω.val
      measurable := fun k => ((a.data i).measurable k).comp (conditioned_subtype hB _)
      squareIntegrable := fun k =>
        (((a.data i).squareIntegrable k).of_measure_le_smul (ENNReal.inv_ne_top.mpr hp)
          (cond_dom P B)).comp_measurePreserving (conditioned_preserving hB hp) }

variable [IsProbabilityMeasure P]
theorem spaceTime_map :
    MeasurePreserving (Prod.map id (Prod.map Subtype.val id))
      (μ (conditioned hB hp)) (μ (P[|B])) :=
  (MeasurePreserving.id _).prod
    ((conditioned_preserving hB hp).prod (MeasurePreserving.id _))

def fieldMap : FieldL2 P →L[ℝ] FieldL2 (conditioned hB hp) :=
  pull (ENNReal.inv_ne_top.mpr hp) (WhiteTransport.field_dom (cond_dom P B))
    (spaceTime_map hB hp)

def valueMap : Lp ℝ 2 P →L[ℝ] Lp ℝ 2 (conditioned hB hp) :=
  pull (ENNReal.inv_ne_top.mpr hp) (cond_dom P B) (conditioned_preserving hB hp)

theorem grid_field (a : GridRep P F) :
    fieldMap hB hp a.field = (grid hB hp a).field := by
  exact pull_class (ENNReal.inv_ne_top.mpr hp) (WhiteTransport.field_dom (cond_dom P B))
    (spaceTime_map hB hp) (a.grid.field_memLp a.data)
    ((grid hB hp a).grid.field_memLp (grid hB hp a).data)

theorem grid_value (W : WhiteNoise P F) (a : GridRep P F) :
    valueMap hB hp (a.value W) = (grid hB hp a).value (conditionWhite W hB hp) := by
  exact pull_class (ENNReal.inv_ne_top.mpr hp) (cond_dom P B)
    (conditioned_preserving hB hp) (a.grid.memLp_integral a.data W)
    ((grid hB hp a).grid.memLp_integral (grid hB hp a).data (conditionWhite W hB hp))

end Condition
end Unified.Shift
