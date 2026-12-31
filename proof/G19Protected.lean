import G19Extension
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild
open SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open SHEClosed.Actual.Tight SHEClosed.Actual.PathSpace SHEClosed.Actual.Inclusion
open SheTheorem Unified.Stable
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEUnified.Group19.Triangle

open SHEClosed.Actual.Limit 
variable {Ω Λ : Type*} [m : MeasurableSpace Ω] [l : MeasurableSpace Λ]
  {P : Measure Ω} {Q : Measure Λ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {F : Filtration ℝ≥0 m} {J : Filtration ℝ≥0 l} {p : Λ → Ω}
  {X : ℕ → Ω → Space} {Z : Λ → Space}
  {u : Paths.Field Ω} {v : ℕ → Paths.Field Ω} {γ : ℝ} {a : Stable.Index}

structure Protects (P : Measure Ω) (F : Filtration ℝ≥0 m) (Q : Measure Λ)
    (J : Filtration ℝ≥0 l) (p : Λ → Ω) : Prop extends Retains P F Q J p where
  future : ∀ H : ℝ≥0 → MeasurableSpace Ω, OpenFuture P H →
    (∀ t, Indep (F t) (H t) P) → ∀ t, Indep (J t) ((H t).comap p) Q

def mixed (F : Filtration ℝ≥0 m) (hp : Measurable p) (hz : Measurable Z) :
    Filtration ℝ≥0 l where
  seq t := (F t).comap p ⊔ pastFilter hz t
  mono' _ _ h := sup_le_sup (MeasurableSpace.comap_mono (F.mono h)) ((pastFilter hz).mono h)
  le' t := sup_le ((MeasurableSpace.comap_mono (F.le t)).trans hp.comap_le)
    ((pastFilter hz).le t)

theorem past_stage [F.IsComplete P] {x : Ω → Space} (hv : Paths.PredictableField F.predictable u)
    (hr : represents P read x u) (t : ℝ≥0) :
    Measurable[F t] (pastField t ∘ x) := by
  apply @Measurable.of_eval Ω Obs (fun _ => ℝ) (F t) _
  rintro ⟨i,c⟩
  by_cases h : 2 ≤ c.1 ∧ Limit.start i c ≤ t
  · simp only [Function.comp_def,pastField,ite_eq_left h]
    exact (field_known hv hr h.1 i).mono (F.mono h.2) le_rfl
  simp only [Function.comp_def,pastField,ite_eq_right h]
  exact measurable_const

theorem protect_limit [F.IsComplete P] [Q.IsComplete] (hp : MeasurePreserving p Q P)
    (hz : Measurable Z) (hv : ∀ n, Paths.PredictableField F.predictable (v n))
    (hr : ∀ n, represents P read (X n) (v n))
    (he : EventConvergence P X Q p Z) :
    Protects P F Q (usual Q (mixed F hp.measurable hz)) p := by
  let J := mixed F hp.measurable hz
  refine ⟨⟨hp,fun t => le_trans le_sup_left (le_usual (P:=Q) J t)⟩,?_⟩
  intro H h hi
  apply (h.lift hp).right (F:=J)
  intro t
  have g := event_independence (F.le t) (h.small t) (hi t) hp
    (fun n => past_stage (hv n) (hr n) t)
    ((pastField_cont t).measurable.comp hz) (he.continuous (pastField_cont t))
  exact indep_of_indep_of_le g (sup_le_sup le_rfl (field_le Z t)) le_rfl

theorem limit_display [Q.IsComplete] (hp : Measurable p) (hz : Measurable Z)
    (F : Filtration ℝ≥0 m) :
    Paths.PredictableField (usual Q (mixed F hp hz)).predictable (display Z) ∧
    represents Q read Z (display Z) := by
  have h : pastFilter hz ≤ usual Q (mixed F hp hz) :=
    fun t => le_trans le_sup_right (le_usual (P:=Q) (mixed F hp hz) t)
  refine ⟨display_pred h,?_⟩
  have g := limit_rep (display_pred h) (display_local (P:=Q) h)
  rwa [path_display h] at g

end SHEUnified.Group19.Triangle
end

#check @SHEUnified.Group19.Triangle.Protects
#print axioms SHEUnified.Group19.Triangle.Protects
#check @SHEUnified.Group19.Triangle.mixed
#print axioms SHEUnified.Group19.Triangle.mixed
#check @SHEUnified.Group19.Triangle.past_stage
#print axioms SHEUnified.Group19.Triangle.past_stage
#check @SHEUnified.Group19.Triangle.protect_limit
#print axioms SHEUnified.Group19.Triangle.protect_limit
#check @SHEUnified.Group19.Triangle.limit_display
#print axioms SHEUnified.Group19.Triangle.limit_display

