import G19Protected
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

theorem Protects.white {W B : WhiteNoise P F} (r : Protects P F Q J p)
    (pair : whitePair W B) :
    ∃ W' B' : WhiteNoise Q J, whitePair W' B' ∧
      (∀ A, W'.value A = W.value A ∘ p) ∧ (∀ A, B'.value A = B.value A ∘ p) ∧
      WhiteRecord B' address (Limit.white B ∘ p) := by
  have h (t) := r.future _ ((future_white W).join (future_white B)) pair.2 t
  simp only [MeasurableSpace.comap_sup] at h
  let W' := projectWhite W r.law r.past (fun t => indep_of_indep_of_le_right (h t) le_sup_left)
  let B' := projectWhite B r.law r.past (fun t => indep_of_indep_of_le_right (h t) le_sup_right)
  have hm (D : WhiteNoise P F) : Measurable (fun w A => D.value A w) :=
    Measurable.of_eval D.measurable
  refine ⟨W',B',⟨transported_indepFun (p:=p) r.law (hm W) (hm B) pair.1,?_⟩,
    fun _ => rfl,fun _ => rfl,fun i c hc =>
    r.law.quasiMeasurePreserving.ae (white_record B i c hc)⟩
  intro t
  change Indep _ (futureNoise (fun A => W.value A ∘ p) t ⊔
    futureNoise (fun A => B.value A ∘ p) t) _
  rw [noise_comap,noise_comap]
  exact h t

theorem Protects.marked [F.IsComplete P] [F.IsRightContinuous]
    [J.IsComplete Q] [J.IsRightContinuous] {D B : MarkedPRM a P F}
    (r : Protects P F Q J p) (pair : markedPair D B) :
    ∃ D' B' : MarkedPRM a Q J, markedPair D' B' ∧
      D'.N = D.N ∘ p ∧ B'.N = B.N ∘ p ∧
      (∀ A, D'.count A = D.count A ∘ p) ∧ (∀ A, B'.count A = B.count A ∘ p) ∧
      StableRecord B' address (Limit.stable B ∘ p) := by
  have h (t) := r.future _ ((future_marked D).join (future_marked B)) pair.2.2 t
  simp only [MeasurableSpace.comap_sup] at h
  let D' := pull_driver D r.law r.past (by
    intro t
    rw [counts_comap]
    exact indep_of_indep_of_le_right (h t) le_sup_left)
  let B' := pull_driver B r.law r.past (by
    intro t
    rw [counts_comap]
    exact indep_of_indep_of_le_right (h t) le_sup_right)
  have hm (A : MarkedPRM a P F) : Measurable (fun w C => A.count C w) :=
    Measurable.of_eval A.measurable
  refine ⟨D',B',⟨transported_indepFun (p:=p) r.law (measure_read D) (measure_read B) pair.1,
    transported_indepFun (p:=p) r.law (hm D) (hm B) pair.2.1,?_⟩,rfl,rfl,fun _ => rfl,fun _ => rfl,?_⟩
  · intro t
    change Indep _ (futureCounts (fun A => D.count A ∘ p) t ⊔
      futureCounts (fun A => B.count A ∘ p) t) _
    rw [counts_comap,counts_comap]
    exact h t
  intro i c hc
  obtain ⟨I,hI,he⟩ := stable_record B i c hc
  exact ⟨fun t => I t ∘ p,r.toRetains.compensated (B:=B') (D:=B) rfl hI,
    r.law.quasiMeasurePreserving.ae he⟩

end SHEUnified.Group19.Triangle
end

#check @SHEUnified.Group19.Triangle.Protects.white
#print axioms SHEUnified.Group19.Triangle.Protects.white
#check @SHEUnified.Group19.Triangle.Protects.marked
#print axioms SHEUnified.Group19.Triangle.Protects.marked

