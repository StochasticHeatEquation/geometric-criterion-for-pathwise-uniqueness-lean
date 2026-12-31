import TriHeatExtension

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

variable {A B : Ω → ArrayR} {φ : ℕ → ℕ}

theorem Joint.past (_j : Joint P u V A B Q φ) (s : SchemePath d .power γ μ Z u)
    (q : Approx b h ν u V) (i : ℕ) (t : ℝ≥0) :
    seen (path (V (φ i))) t ≤ F t :=
  past_le (q (φ i)).predictable
    ((q (φ i)).represented (Group02.RegDensity.pred s) (Nat.succ_pos _)) t

open Unified.Stable

theorem Joint.white_lift (j : Joint P u V A B Q φ) (s : SchemePath d .power γ μ Z u)
    (q : Approx b h ν u V) {W D : WhiteNoise P F} (pair : whitePair W D) :
    ∃ W' D' : WhiteNoise (prob Q) (history Q F),
      (∀ C, W'.value C = W.value C ∘ old Q) ∧
      (∀ C, D'.value C = D.value C ∘ old Q) ∧ whitePair W' D' := by
  have r := retain F j.old_law
  have ht (t : ℝ≥0) := future j.old_law j.relative (j.past s q)
    ((future_white W).join (future_white D)) pair.2 t
  simp only [MeasurableSpace.comap_sup] at ht
  let W' := projectWhite W r.law r.past
    (fun t => indep_of_indep_of_le_right (ht t) le_sup_left)
  let D' := projectWhite D r.law r.past
    (fun t => indep_of_indep_of_le_right (ht t) le_sup_right)
  have hw : Measurable (fun w C => W.value C w) := Measurable.of_eval W.measurable
  have hd : Measurable (fun w C => D.value C w) := Measurable.of_eval D.measurable
  refine ⟨W',D',fun _ => rfl,fun _ => rfl,transported_indepFun (p:=old Q) r.law hw hd pair.1,?_⟩
  intro t
  change Indep _ (futureNoise (fun C => W.value C ∘ old Q) t ⊔
    futureNoise (fun C => D.value C ∘ old Q) t) _
  rw [noise_comap,noise_comap]
  exact ht t

theorem Joint.marked_lift (j : Joint P u V A B Q φ) (s : SchemePath d .power γ μ Z u)
    (q : Approx b h ν u V) {δ : Stable.Index} {W D : MarkedPRM δ P F}
    (pair : markedPair W D) :
    ∃ W' D' : MarkedPRM δ (prob Q) (history Q F),
      W'.N = W.N ∘ old Q ∧ D'.N = D.N ∘ old Q ∧
      (∀ C, W'.count C = W.count C ∘ old Q) ∧ (∀ C, D'.count C = D.count C ∘ old Q) ∧
      markedPair W' D' := by
  have r := retain F j.old_law
  have ht (t : ℝ≥0) := future j.old_law j.relative (j.past s q)
    ((future_marked W).join (future_marked D)) pair.2.2 t
  simp only [MeasurableSpace.comap_sup] at ht
  let W' := pull_driver W r.law r.past (by
    intro t
    rw [counts_comap]
    exact indep_of_indep_of_le_right (ht t) le_sup_left)
  let D' := pull_driver D r.law r.past (by
    intro t
    rw [counts_comap]
    exact indep_of_indep_of_le_right (ht t) le_sup_right)
  have hw : Measurable (fun w C => W.count C w) := Measurable.of_eval W.measurable
  have hd : Measurable (fun w C => D.count C w) := Measurable.of_eval D.measurable
  refine ⟨W',D',rfl,rfl,fun _ => rfl,fun _ => rfl,
    transported_indepFun (p:=old Q) r.law (measure_read W) (measure_read D) pair.1,
    transported_indepFun (p:=old Q) r.law hw hd pair.2.1,?_⟩
  intro t
  change Indep _ (futureCounts (fun C => W.count C ∘ old Q) t ⊔
    futureCounts (fun C => D.count C ∘ old Q) t) _
  rw [counts_comap,counts_comap]
  exact ht t

omit [F.IsRightContinuous] [F.IsComplete P] in
theorem white_record_pull {W : WhiteNoise P F} {W' : WhiteNoise (prob Q) (history Q F)}
    (hq : Q.map Prod.fst = P) (hw : ∀ C, W'.value C = W.value C ∘ old Q) :
    WhiteRecord W' address (Limit.white W ∘ old Q) := by
  intro i c hc
  rw [hw]
  exact (retain F hq).law.quasiMeasurePreserving.ae (white_record W i c hc)

theorem stable_record_pull {δ : Stable.Index} {D : MarkedPRM δ P F}
    {D' : MarkedPRM δ (prob Q) (history Q F)}
    (hq : Q.map Prod.fst = P) (hd : D'.N = D.N ∘ old Q) :
    StableRecord D' address (Limit.stable D ∘ old Q) := by
  intro i c hc
  obtain ⟨I,hI,he⟩ := stable_record D i c hc
  exact ⟨fun t => I t ∘ old Q,(retain F hq).compensated hd hI,
    (retain F hq).law.quasiMeasurePreserving.ae he⟩

end SHEUnified.TriHeat
end
