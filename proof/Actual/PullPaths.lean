import Actual.OrderedExistence
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Inclusion
open SheTheorem Stable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {Λ : Type*} [l : MeasurableSpace Λ] {Q : Measure Λ} {G : Filtration ℝ≥0 l} {p : Λ → Ω}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    {a γ : ℝ} {δ : Index} {H : ℝ≥0 → Ω → ℝ → ℝ}

/-- A map from an extension to the original experiment. No independence
between the added randomness and the sampled solution is required. -/
structure Retains (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (Q : Measure Λ) (G : Filtration ℝ≥0 l) (p : Λ → Ω) : Prop where
  law : MeasurePreserving p Q P
  past : ∀ t, (F t).comap p ≤ G t

def process (p : Λ → Ω) (X : Paths.Process Ω) : Paths.Process Λ :=
  fun t z => X t (p z)

def field (p : Λ → Ω) (u : Paths.Field Ω) : Paths.Field Λ :=
  fun t z => u t (p z)

def realField (p : Λ → Ω) (H : ℝ≥0 → Ω → ℝ → ℝ) : ℝ≥0 → Λ → ℝ → ℝ :=
  fun t z => H t (p z)

variable (h : Retains P F Q G p)
include h

theorem Retains.atTime (t : ℝ≥0) : @Measurable Λ Ω (G t) (F t) p :=
  measurable_iff_comap_le.mpr (h.past t)

theorem Retains.pred :
    @Measurable _ _ G.predictable F.predictable (Prod.map (id : ℝ≥0 → ℝ≥0) p) := by
  apply @measurable_generateFrom _ _ G.predictable
  rintro _ (⟨A,hA,rfl⟩|⟨t,A,hA,rfl⟩)
  · exact measurableSet_predictable_singleton_bot_prod (h.atTime ⊥ hA)
  · exact measurableSet_predictable_Ioi_prod (h.atTime t hA)

theorem Retains.predField (hu : Paths.PredictableField F.predictable u) :
    Paths.PredictableField G.predictable (field p u) :=
  Measurable.comp hu (h.pred.prodMap measurable_id)

theorem Retains.realPred (hu : SheTheorem.PredictableField F H) :
    SheTheorem.PredictableField G (realField p H) :=
  Measurable.comp hu (h.pred.prodMap measurable_id)

variable [IsProbabilityMeasure Q]

theorem Retains.weak (hu : Paths.WeakData P F a μ X u) :
    Paths.WeakData Q G a μ (process p X) (field p u) :=
  ⟨fun t => (hu.adapted t).comp (h.atTime t),
    h.law.quasiMeasurePreserving.ae hu.initial,
    h.law.quasiMeasurePreserving.ae hu.cadlag,
    fun he => h.law.quasiMeasurePreserving.ae (hu.gaussian he),h.predField hu.predictable,
    (h.law.prod (MeasurePreserving.id _)).quasiMeasurePreserving.ae hu.leftDensity⟩

theorem Retains.paths (hu : Paths.PathData P F a μ X u) :
    Paths.PathData Q G a μ (process p X) (field p u) := by
  have hv := h.weak hu.weakData
  refine ⟨hv.adapted,hv.initial,hv.cadlag,hv.gaussian,hv.predictable,hv.leftDensity,?_⟩
  intro t ht
  obtain ⟨v,hm,he⟩ := hu.fixed t ht
  exact ⟨v ∘ p,fun x => (hm x).comp h.law.measurable,h.law.quasiMeasurePreserving.ae he⟩

end SHEClosed.Actual.Inclusion
