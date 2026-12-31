import TriHeatProduct

open MeasureTheory Set Filter SheTheorem Unified Unified.Local16
open SHEClosed.Actual.Tight
open SHEUnified.Group19.Triangle.Slab
open Group02.RegDensity ClockRoot
open scoped NNReal ENNReal Topology Unified.Conv
noncomputable section
namespace SHEUnified.TriHeat
set_option maxHeartbeats 1000000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {a γ : ℝ} {T k : ℕ} {μ ν : FiniteMeasure ℝ} {u v : Paths.Field Ω}
    {Z : Paths.Process Ω} {d b : ClockRoot.Driver P F a}
    {N : ℝ≥0 → Ω → Conv.Space} {h : RootAux.Admissible a γ}

open SHEClosed.Actual SHEClosed.Actual.PathSpace SHEClosed.Actual.Limit
open SHEUnified.Group19.Triangle
open ProbabilityTheory TopologicalSpace
variable {V : ℕ → Paths.Field Ω} {Q : Measure (Ω × Space)} [IsProbabilityMeasure Q]

open Unified.Stable SHEUnified.Group19
open scoped Range

theorem copied_one_future {R S : MeasurableSpace Ω} (hr : R ≤ m) (hs : S ≤ m)
    (hi : Indep R S P) :
    Indep (m.comap Prod.fst ⊔ R.comap Prod.snd)
      (S.comap Prod.snd) (letI : MeasurableSpace Ω := m; P.prod P) := by
  let : MeasurableSpace Ω := m
  have hb {A B : MeasurableSpace Ω} (ha : A ≤ m) (hb : B ≤ m) :
      ∀ E ∈ rectangles A B, MeasurableSet[m.prod m] E := by
    rintro _ ⟨U,V,hu,hv,rfl⟩
    exact (ha U hu).prod (hb V hv)
  have hd : IndepSets (rectangles m R) (rectangles ⊥ S) (P.prod P) := by
    rw [IndepSets_iff]
    have h0 := indep_bot_right (μ:=P) m
    rw [Indep_iff] at hi h0
    rintro _ _ ⟨U,V,hu,hv,rfl⟩ ⟨A,B,ha,hb',rfl⟩
    rw [prod_inter_prod,Measure.prod_prod,Measure.prod_prod,Measure.prod_prod,
      h0 U A hu ha,hi V B hv hb']
    exact mul_mul_mul_comm _ _ _ _
  have h := indep_of_indep_of_le (IndepSets.indep' (hb le_rfl hr) (hb bot_le hs)
    (rectangle_system _ _) (rectangle_system _ _) hd) (rectangle_sigma m R) (rectangle_sigma ⊥ S)
  simpa only [MeasurableSpace.comap_bot,bot_sup_eq] using h

omit [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P] in
theorem usual_mono {P : Measure Ω} [P.IsComplete] {G J : Filtration ℝ≥0 m}
    (h : G ≤ J) : usual P G ≤ usual P J := by
  intro t
  unfold usual
  rw [Filtration.rightCont_apply,Filtration.rightCont_apply]
  by_cases ht : (𝓝[>] t).NeBot <;> simp only [ht,ite_true,ite_false]
  · exact iInf_mono fun s => iInf_mono fun _ => aug_mono (P:=P) (h s)
  exact aug_mono (P:=P) (h t)

/-- Only the first sample is fully disclosed. The independent sample keeps
its own history, including at positive times. -/
def frozenBase (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 m) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (Twice P)) where
  seq t := m.comap (Triangle.first P) ⊔ (F t).comap (Triangle.second P)
  mono' _ _ h := sup_le_sup le_rfl (MeasurableSpace.comap_mono (F.mono h))
  le' t := sup_le (first_law P).measurable.comap_le
    ((MeasurableSpace.comap_mono (F.le t)).trans (second_law P).measurable.comap_le)

abbrev frozenF (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 m) :=
  usual (twice P) (frozenBase P F)

theorem product_le_frozen (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 m) :
    productF P F ≤ frozenF P F :=
  usual_mono fun t => sup_le_sup (MeasurableSpace.comap_mono (F.le t)) le_rfl

omit [F.IsRightContinuous] [F.IsComplete P] in
theorem frozen_future {H : ℝ≥0 → MeasurableSpace Ω} (h : OpenFuture P H)
    (hi : ∀ t, Indep (F t) (H t) P) (t : ℝ≥0) :
    Indep (frozenF P F t) ((H t).comap (Triangle.second P)) (twice P) := by
  refine (h.lift (second_law P)).right (F:=frozenBase P F) ?_ t
  intro s
  have he := copied_one_future (F.le s) (h.small s) (hi s)
  rw [Indep_iff] at he ⊢
  exact he

omit [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P] [IsProbabilityMeasure Q] in
theorem history_mono {G J : Filtration ℝ≥0 m} (h : G ≤ J) : history Q G ≤ history Q J :=
  usual_mono fun t => sup_le_sup (MeasurableSpace.comap_mono (h t)) le_rfl

end SHEUnified.TriHeat
end
