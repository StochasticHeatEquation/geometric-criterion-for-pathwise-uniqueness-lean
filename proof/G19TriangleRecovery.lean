import G19TriangleIntegral

open ProbabilityTheory MeasureTheory Set Filter Unified Unified.Mild Unified.Stable SheTheorem
open SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual SHEClosed.Actual.PathSpace
open SHEClosed.Actual.Limit DotIntegrals.Recorded
open scoped NNReal ENNReal Topology BoundedContinuousFunction

noncomputable section
namespace SHEUnified.Group19.Triangle.Slab

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {Λ : Type*} [l : MeasurableSpace Λ] {Q : Measure Λ} [IsProbabilityMeasure Q]
    {G : Filtration ℝ≥0 l} [G.IsComplete Q] [G.IsRightContinuous]
    {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {X : ℕ → Λ → E} {Z : Ω → E} {π : E → Space × Space} {k : ℕ → ℕ}
    {R : E → ArrayR} {idx : Record}
    {un vn : ℕ → Paths.Field Λ} {u v : Paths.Field Ω}
    {r : Range} {g : Test} {a : Stable.Index}
    {γ : ℝ} {δ : FiniteMeasure ℝ}
variable (o : Observation Q G P F X Z π k R un vn u v)

def exponent {α : ℝ} (h : Admissible α γ) := params h.lower h.upper h.power h.sub

def stageWhite (o : Observation Q G P F X Z π k R un vn u v)
    (h : Admissible 2 γ) (B : WhiteNoise Q G) (i : ℕ) :=
  (show Gaussian.Multiplier B 1 ((exponent h).stageField (k i) (un i) (vn i))
    from ⟨(exponent h).stage_inputs (o.before i) (k i)⟩).noise

include o in
theorem stageMarks (h : Admissible a.val γ) (B : MarkedPRM a Q G) :
    ∃ I : ℕ → ℝ≥0 → Test → Λ → ℝ, ∀ i,
      MarkTests B ((exponent h).stageField (k i) (un i) (vn i)) (I i) := by
  choose I hi using fun i => mark_tests B ((exponent h).stage_inputs (o.before i) (k i))
  exact ⟨I,hi⟩

/-- The limit process is reconstructed on the basis carrying the *recorded*
second driver. Neither the difference process nor convergence of its
stochastic integrals is an input. -/
theorem white_increment (h : Admissible 2 γ) {B : WhiteNoise Q G} {W : WhiteNoise P F}
    (rb : ∀ i, WhiteRecord B idx (R ∘ X i)) (rwht : WhiteRecord W idx (R ∘ Z))
    (res : RationalResidual Q δ (fun i => Prod.snd ∘ π ∘ X i)
      (fun i f => rampAt (stageWhite o h B i) f)) :
    ∃ V : Paths.Process Ω, Paths.WeakData P F 2 δ V v ∧
      ∃ pg : Paths.PredictableField F.predictable (source 2 γ u v),
        ∀ f, ∀ hf : Gaussian.IsTest f, Gaussian.WeakIdentity W 1 δ V (source 2 γ u v) pg f hf := by
  let r := exponent h
  have b : ∀ i, Gaussian.Multiplier B 1 (r.stageField (k i) (un i) (vn i)) :=
    fun i => ⟨r.stage_inputs (o.before i) (k i)⟩
  have w : Gaussian.Multiplier W 1 (r.finalField u v) := ⟨r.final_inputs o.after⟩
  have law := tested_ramps (I:=stageWhite o h B) (J:=w.noise) o
    (fun i => white_tests (b i)) (white_tests w)
    (fun N _ hg => white_graph (r:=r) o rb rwht rfl b w N hg)
  have lv := represented_local coords o.after.xv o.after.pv
  have avg := averaged_from_ramps o.after.pv lv (white_tests w) res law
  obtain ⟨V,hV,_,eq⟩ := recover_white o.after.pv lv w.predictable w avg
  exact ⟨V,hV,w.predictable,eq⟩

include o in
theorem marked_increment (h : Admissible a.val γ)
    {B : MarkedPRM a Q G} {D : MarkedPRM a P F}
    (rb : ∀ i, StableRecord B idx (R ∘ X i)) (rd : StableRecord D idx (R ∘ Z))
    {I : ℕ → ℝ≥0 → Test → Λ → ℝ}
    (hi : ∀ i, MarkTests B ((exponent h).stageField (k i) (un i) (vn i)) (I i))
    (res : RationalResidual Q δ (fun i => Prod.snd ∘ π ∘ X i)
      (fun i f => rampAt (I i) f)) :
    ∃ V : Paths.Process Ω, Paths.WeakData P F a.val δ V v ∧
      ∀ f, Gaussian.IsTest f → LocalIdentity D 1 δ V (source a.val γ u v) f := by
  let r := exponent h
  have hm := r.final_inputs o.after
  obtain ⟨J,hj⟩ := mark_tests D hm
  have ti : ∀ i, Tests Q (I i) := fun i =>
    stable_tests (D:=B) (r.stage_inputs (o.before i) (k i)) (fun f t => I i t f) (hi i)
  have tj : Tests P J := stable_tests (D:=D) hm (fun f t => J t f) hj
  have law := tested_ramps o ti tj
    (fun N _ hg => marked_graph (r:=r) (I:=I) (J:=J) o rb rd rfl hi hj N hg)
  have lv := represented_local coords o.after.xv o.after.pv
  have avg := averaged_from_ramps o.after.pv lv tj res law
  obtain ⟨V,hV,_,eq⟩ := recover_marked (H:=J) D o.after.pv lv hm hj avg
  exact ⟨V,hV,eq⟩

end SHEUnified.Group19.Triangle.Slab
end
