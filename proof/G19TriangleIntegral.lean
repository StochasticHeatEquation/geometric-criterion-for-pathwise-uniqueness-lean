import G19TriangleRisk
import G19DRamp

open MeasureTheory Set Filter Unified Unified.Mild Unified.Stable SheTheorem
open SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual SHEClosed.Actual.PathSpace
open SHEClosed.Actual.Limit DotIntegrals.Recorded
open scoped NNReal ENNReal Topology BoundedContinuousFunction

noncomputable section
namespace SHEUnified.Group19.Triangle.Slab
open scoped Range

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {Λ : Type*} [l : MeasurableSpace Λ] {Q : Measure Λ} [IsProbabilityMeasure Q]
    {G : Filtration ℝ≥0 l} [G.IsComplete Q] [G.IsRightContinuous]
    {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {X : ℕ → Λ → E} {Z : Ω → E} {π : E → Space × Space} {k : ℕ → ℕ}
    {R : E → ArrayR} {idx : Record}
    {un vn : ℕ → Paths.Field Λ} {u v : Paths.Field Ω}
    {r : Range} {g : Test} {a : Stable.Index}

/-- The common observation and both physical fields are retained. The
prelimit space is fixed, as in the product construction. -/
structure Observation (Q : Measure Λ) [IsProbabilityMeasure Q] (G : Filtration ℝ≥0 l)
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 m)
    (X : ℕ → Λ → E) (Z : Ω → E) (π : E → Space × Space) (k : ℕ → ℕ) (R : E → ArrayR)
    (un vn : ℕ → Paths.Field Λ) (u v : Paths.Field Ω) : Prop where
  paths : Continuous π
  records : Continuous R
  diverges : Tendsto k atTop atTop
  law : TendstoInDistribution X atTop Z (fun _ => Q) P
  before : ∀ i, Realizes Q G (π ∘ X i) (un i) (vn i)
  after : Realizes P F (π ∘ Z) u v

variable (o : Observation Q G P F X Z π k R un vn u v)

include o in
theorem white_graph {B : WhiteNoise Q G} {W : WhiteNoise P F}
    (rb : ∀ i, WhiteRecord B idx (R ∘ X i)) (rwht : WhiteRecord W idx (R ∘ Z))
    (e : r.α = 2)
    (b : ∀ i, Gaussian.Multiplier B 1 (r.stageField (k i) (un i) (vn i)))
    (w : Gaussian.Multiplier W 1 (r.finalField u v))
    (N : ℕ) (hg : Good g) :
    TendstoInDistribution (fun i z => (X i z,(b i).noise N g z)) atTop
      (fun z => (Z z,w.noise N g z)) (fun _ => Q) P := by
  refine r.law_of_risks (idx:=idx) N hg o.paths o.diverges o.law o.records
    (I:=fun i => (b i).noise N g) (L:=w.noise N g)
    (fun i => (((b i).noise_adapted hg N).mono (G.le _) le_rfl).aemeasurable)
    (((w.noise_adapted hg N).mono (F.le _) le_rfl).aemeasurable) ?_
  intro ε he η hη
  obtain ⟨d,hd,h1,ht⟩ := white_small he hη
  refine ⟨d,hd,?_,?_⟩
  · intro i
    rw [e]
    exact white_risk_actual (X:=r.expand N (r.truncated N (k i) ∘ π) (X i))
      (R:=R ∘ Prod.fst) (q:=fun x : E × r.V N => ⇑x.2)
      (b i) (rb i) hg (r.stage_rep (o.before i) N (k i)) he h1 ht
  · rw [e]
    exact white_risk_actual (X:=r.expand N (r.amplitude N ∘ π) Z)
      (R:=R ∘ Prod.fst) (q:=fun x : E × r.V N => ⇑x.2)
      w rwht hg (r.final_rep o.after N) he h1 ht

def MarkTests (D : MarkedPRM a P F) (b : Paths.Field Ω) (J : ℝ≥0 → Test → Ω → ℝ) :=
  ∀ f, Good f → Compensated D (timeMarkField 1 b f) (fun s => J s f) ∧
    Adapted F (fun s => J s f) ∧ ∀ w, IsCadlag (fun s => J s f w)

theorem mark_tests (D : MarkedPRM a P F) {b : Paths.Field Ω}
    (hb : Inputs P F a.val 1 b) : ∃ J, MarkTests D b J := by
  obtain ⟨I,hI,_⟩ := jump_ramps D hb
  exact ⟨fun t f => I f t,hI⟩

include o in
theorem marked_graph {B : MarkedPRM a Q G} {D : MarkedPRM a P F}
    (rb : ∀ i, StableRecord B idx (R ∘ X i)) (rd : StableRecord D idx (R ∘ Z))
    (e : r.α = a.val)
    {I : ℕ → ℝ≥0 → Test → Λ → ℝ} {J : ℝ≥0 → Test → Ω → ℝ}
    (b : ∀ i, MarkTests B (r.stageField (k i) (un i) (vn i)) (I i))
    (w : MarkTests D (r.finalField u v) J)
    (N : ℕ) (hg : Good g) :
    TendstoInDistribution (fun i z => (X i z,I i N g z)) atTop
      (fun z => (Z z,J N g z)) (fun _ => Q) P := by
  refine r.law_of_risks (idx:=idx) N hg o.paths o.diverges o.law o.records
    (I:=fun i => I i N g) (L:=J N g)
    (fun i => (((b i g hg).2.1 N).mono (G.le _) le_rfl).aemeasurable)
    ((((w g hg).2.1 N).mono (F.le _) le_rfl).aemeasurable) ?_
  intro ε he η hη
  obtain ⟨d,hd,ht⟩ := modulus_small (zero_lt_one.trans a.property.1)
    (BridgeScale.C_lt_top a).ne he hη
  refine ⟨d,hd,?_,?_⟩
  · intro i
    rw [e]
    exact marked_risk_actual (N:=N) (b:=a) (D:=B) (I:=fun s => I i s g) (g:=g) (a:=r.stageField (k i) (un i) (vn i)) (X:=r.expand N (r.truncated N (k i) ∘ π) (X i))
      (R:=R ∘ Prod.fst) (q:=fun x : E × r.V N => ⇑x.2)
      (b i g hg).1 (r.stage_inputs (o.before i) (k i)).predictable (rb i)
      hg (r.stage_rep (o.before i) N (k i)) he ht
  · rw [e]
    exact marked_risk_actual (N:=N) (b:=a) (D:=D) (I:=fun s => J s g) (g:=g) (a:=r.finalField u v) (X:=r.expand N (r.amplitude N ∘ π) Z)
      (R:=R ∘ Prod.fst) (q:=fun x : E × r.V N => ⇑x.2)
      (w g hg).1 (r.final_inputs o.after).predictable rd hg (r.final_rep o.after N) he ht

include o in
/-- One joint convergence statement suffices for every positive rational
ramp. No evaluation of a path at an exceptional deterministic time. -/
theorem tested_ramps {I : ℕ → ℝ≥0 → Test → Λ → ℝ} {J : ℝ≥0 → Test → Ω → ℝ}
    (ti : ∀ i, Tests Q (I i)) (tj : Tests P J)
    (law : ∀ (N : ℕ) (f : Test), Good f →
      TendstoInDistribution (fun i w => (X i w,I i N f w)) atTop
        (fun w => (Z w,J N f w)) (fun _ => Q) P) :
    RampConvergence Q P (fun i => Prod.snd ∘ π ∘ X i) v
      (fun i f => rampAt (I i) f) J := by
  intro f _ q hq
  let φ := f.toBoundedContinuousFunction
  obtain ⟨N,hN⟩ := exists_nat_ge (q:ℝ)
  have ht : (q:ℝ) ≤ (↑(N:ℝ≥0):ℝ) := by simpa using hN
  have hc : Continuous (fun p : E × ℝ => ((π p.1).2,p.2)) :=
    (o.paths.comp continuous_fst).snd.prodMk continuous_snd
  have h := (law N _ (ramp_good (Real.toNNReal q) φ)).continuous_comp hc
  refine h.congr ?_ ?_
  · intro i
    filter_upwards [ramp_agrees (ti i) φ hq ht] with w hw
    exact Prod.ext rfl hw
  · filter_upwards [ramp_agrees tj φ hq ht,represented_path o.after.pv o.after.xv] with w hw hp
    exact Prod.ext hp hw

end SHEUnified.Group19.Triangle.Slab
end
