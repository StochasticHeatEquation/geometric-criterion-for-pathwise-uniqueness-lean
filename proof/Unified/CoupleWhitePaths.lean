import Unified.ResolveCondition

/-! Predictable fields and measure-valued paths under a filtered map between
probability spaces. The two spaces may belong to different universes. -/
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Couple

variable {Ω Δ : Type*} [m : MeasurableSpace Ω] [m' : MeasurableSpace Δ]
    {P : Measure Ω} {Q : Measure Δ}
    {F : Filtration ℝ≥0 m} {G : Filtration ℝ≥0 m'}
    {f : Δ → Ω} {a : ℝ} {ξ : Ω → FiniteMeasure ℝ}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ}

theorem pred_lift (ha : ∀ t, @Measurable Δ Ω (G t) (F t) f) :
    @Measurable (ℝ≥0 × Δ) (ℝ≥0 × Ω) G.predictable F.predictable (Prod.map id f) := by
  apply measurable_iff_le_map.mpr
  apply measurableSpace_le_predictable_of_measurableSet
  · intro S hS
    exact measurableSet_predictable_singleton_bot_prod (ha 0 hS)
  · intro i S hS
    exact measurableSet_predictable_Ioi_prod (ha i hS)

theorem pred_prod_lift (ha : ∀ t, @Measurable Δ Ω (G t) (F t) f)
    {E : Type*} [MeasurableSpace E] :
    @Measurable ((ℝ≥0 × Δ) × E) ((ℝ≥0 × Ω) × E)
      (G.predictable.prod inferInstance) (F.predictable.prod inferInstance)
      (Prod.map (Prod.map id f) id) := (pred_lift ha).prodMap measurable_id

theorem white_pred (ha : ∀ t, @Measurable Δ Ω (G t) (F t) f)
    {H : ℝ≥0 → Ω → ℝ → ℝ} (h : PredictableField F H) :
    PredictableField G (fun t ω => H t (f ω)) := Measurable.comp h (pred_prod_lift ha)

theorem white_local (hf : MeasurePreserving f Q P)
    {H : ℝ≥0 → Ω → ℝ → ℝ} (hl : LocallySquareIntegrable P H) :
    LocallySquareIntegrable Q (fun t ω => H t (f ω)) :=
  fun t => hf.quasiMeasurePreserving.ae (hl t)

theorem fixed_lift (hf : MeasurePreserving f Q P) (h : Shift.Fixed X P) :
    Shift.Fixed (fun t ω => X t (f ω)) Q := by
  intro t ht
  obtain ⟨v,hm,he⟩ := h t ht
  exact ⟨v ∘ f,fun x => (hm x).comp hf.measurable,hf.quasiMeasurePreserving.ae he⟩

variable [IsProbabilityMeasure Q]

theorem paths_lift (hf : MeasurePreserving f Q P)
    (ha : ∀ t, @Measurable Δ Ω (G t) (F t) f) (h : Shift.RandomPaths P F a ξ X u) :
    Shift.RandomPaths Q G a (ξ ∘ f) (fun t ω => X t (f ω)) (fun t ω => u t (f ω)) where
  adapted t := (h.adapted t).comp (ha t)
  initial := hf.quasiMeasurePreserving.ae h.initial
  cadlag := hf.quasiMeasurePreserving.ae h.cadlag
  gaussian he := hf.quasiMeasurePreserving.ae (h.gaussian he)
  predictable := Measurable.comp h.predictable (pred_prod_lift ha)
  leftDensity := (hf.prod (MeasurePreserving.id (volume.restrict (Ioi (0:ℝ))))).quasiMeasurePreserving.ae
    h.leftDensity

theorem pathData_lift (hf : MeasurePreserving f Q P)
    (ha : ∀ t, @Measurable Δ Ω (G t) (F t) f) (h : Paths.PathData P F a μ X u) :
    Paths.PathData Q G a μ (fun t ω => X t (f ω)) (fun t ω => u t (f ω)) := by
  have hs : Shift.RandomPaths P F a (fun _ => μ) X u :=
    ⟨h.adapted,h.initial,h.cadlag,h.gaussian,h.predictable,h.leftDensity⟩
  have hv := paths_lift hf ha hs
  exact ⟨hv.adapted,hv.initial,hv.cadlag,hv.gaussian,hv.predictable,hv.leftDensity,
    fixed_lift hf h.fixed⟩

end Unified.Couple
