import Actual.SeriesStable
import Actual.SeriesCoupled
import Actual.OrderedLimit

/- The approximating driver, subsequence, extension and simultaneous order
event are all constructed here. The two applications are I = Bool and
I = Unit. In particular the family of starts need not be ordered. -/
noncomputable section
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
namespace Unified.Local16.Strong
open SHEClosed.Actual SHEClosed.Actual.Tight
open SheTheorem Stable Limit ProbabilityTheory PathSpace Driven
open SHEClosed.Actual.Tight.Series (Enlarged enlarged jointFiltration old newState
  OrderedPaths MarkedPath WhitePath ordered_marked ordered_white stable_series
  prescribed_series gaussian_series keeps embed_old all_visible)

variable {I : Type} [Countable I] (M : I → FiniteMeasure ℝ)
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {γ : ℝ} {δ : Index}

/-- On a given white driver. The old-noise identity is pointwise for
every measurable rectangle, and the old filtration is retained. -/
theorem white_series_above [Nonempty I] (W : WhiteNoise P F) (b : Scheme 2)
    (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1) :
    ∃ (Q : Measure (Ω × Series.Bundle I)) (_ : IsProbabilityMeasure Q)
      (V : WhiteNoise (enlarged Q) (jointFiltration Q F))
      (X : I → Paths.Process (Enlarged Q)) (v : I → Paths.Field (Enlarged Q)),
      MeasurePreserving (old Q) (enlarged Q) P ∧
      (∀ t, (F t).comap (old Q) ≤ jointFiltration Q F t) ∧
      (∀ A, V.value A = W.value A ∘ old Q) ∧
      (∀ i, WhitePath V b γ (M i) (X i) (v i)) ∧
      ∀ᵐ z ∂enlarged Q, OrderedPaths M X z := by
  let j := fun n : ℕ => n+2
  have hp : ∀ n, 0 < j n := fun _ => Nat.succ_pos _
  have hj : StrictMono j := fun _ _ h => Nat.add_lt_add_right h 2
  let A := madeDriver auxiliaryIndex
  obtain ⟨φ,Q,hQ,V,hφ,hq,hf,he,law⟩ :=
    prescribed_series W (fun _ => A) M hp hj.tendsto_atTop b hg hg'
  let Z := fun i : I => Prod.fst ∘ Series.coord i ∘ newState Q
  obtain ⟨X,hx,ho⟩ := ordered_white (fun _ => A) M (j:=j ∘ φ) (fun n => hp (φ n))
    (hj.comp hφ).tendsto_atTop Z (fun i => all_visible i Q F) V b hg hg' law
  exact ⟨Q,hQ,V,X,fun i => display (Z i),hq,hf,he,fun i => (hx i).2,ho⟩

/-- Both the original marked measure and every count are pulled back.
This uses the given driver at each approximation level. -/
theorem marked_series_above (D : MarkedPRM δ P F) (b : Scheme δ.val)
    (hg : 1/δ.val ≤ γ) (hg' : γ < 1) :
    ∃ (Q : Measure (Ω × Series.Bundle I)) (_ : IsProbabilityMeasure Q)
      (B : MarkedPRM δ (enlarged Q) (jointFiltration Q F))
      (X : I → Paths.Process (Enlarged Q)) (v : I → Paths.Field (Enlarged Q)),
      MeasurePreserving (old Q) (enlarged Q) P ∧
      (∀ t, (F t).comap (old Q) ≤ jointFiltration Q F t) ∧
      B.N = D.N ∘ old Q ∧ (∀ A, B.count A = D.count A ∘ old Q) ∧
      (∀ i, MarkedPath B b γ (M i) (X i) (v i)) ∧
      ∀ᵐ z ∂enlarged Q, OrderedPaths M X z := by
  let j := fun n : ℕ => n+2
  have hp : ∀ n, 0 < j n := fun _ => Nat.succ_pos _
  have hj : StrictMono j := fun _ _ h => Nat.add_lt_add_right h 2
  obtain ⟨φ,Q,hQ,B,hφ,hq,_,he,hc,law⟩ := stable_series D M hp hj.tendsto_atTop b hg hg'
  let Z := fun i : I => Prod.fst ∘ Series.coord i ∘ newState Q
  obtain ⟨X,hx,ho⟩ := ordered_marked (fun _ => D) M (j:=j ∘ φ) (fun n => hp (φ n))
    (hj.comp hφ).tendsto_atTop Z (fun i => all_visible i Q F) B b hg hg' law
  exact ⟨Q,hQ,B,X,fun i => display (Z i),keeps hq,embed_old Q F,he,hc,
    fun i => (hx i).2,ho⟩

/-- The white reference experiment keeps the raw standard Borel
coordinate, so a core can be obtained without any assumption on Ω. -/
theorem white_series_sample [Nonempty I] (b : Scheme 2)
    (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1) :
    ∃ (ν : ProbabilityMeasure (Series.Bundle I))
      (W : WhiteNoise (Series.prob ν) (Series.filtration ν))
      (X : I → Paths.Process (Series.Sample ν)) (v : I → Paths.Field (Series.Sample ν)),
      (∀ i, WhitePath W b γ (M i) (X i) (v i)) ∧
      ∀ᵐ z ∂Series.prob ν, OrderedPaths M X z := by
  let j := fun n : ℕ => n+2
  have hp : ∀ n, 0 < j n := fun _ => Nat.succ_pos _
  have hj : StrictMono j := fun _ _ h => Nat.add_lt_add_right h 2
  let A := madeDriver auxiliaryIndex
  obtain ⟨φ,ν,W,hφ,h,law⟩ := gaussian_series (fun _ => A) M hp hj.tendsto_atTop b hg hg'
  let Z := fun i : I => Prod.fst ∘ Series.coord i ∘ Series.read ν
  obtain ⟨X,hx,ho⟩ := ordered_white (fun _ => A) M (j:=j ∘ φ) (fun n => hp (φ n))
    (hj.comp hφ).tendsto_atTop Z (fun i => (h i).visible) W b hg hg' law
  exact ⟨ν,W,X,fun i => display (Z i),fun i => (hx i).2,ho⟩

/-- The marked reference driver is constructed on the original cloud.
Keeping the old marginal allows the same experiment to supply the core. -/
theorem marked_series_sample (δ : Index) (b : Scheme δ.val)
    (hg : 1/δ.val ≤ γ) (hg' : γ < 1) :
    ∃ (Q : Measure (Source δ × Series.Bundle I)) (_ : IsProbabilityMeasure Q)
      (D : MarkedPRM δ (enlarged Q) (jointFiltration Q (sourceFiltration δ)))
      (X : I → Paths.Process (Enlarged Q)) (v : I → Paths.Field (Enlarged Q)),
      MeasurePreserving (old Q) (enlarged Q) (sourceLaw δ) ∧
      (∀ i, MarkedPath D b γ (M i) (X i) (v i)) ∧
      ∀ᵐ z ∂enlarged Q, OrderedPaths M X z := by
  obtain ⟨Q,hQ,D,X,v,hq,_,_,_,hx,ho⟩ :=
    marked_series_above M (madeDriver δ) b hg hg'
  exact ⟨Q,hQ,D,X,v,hq,hx,ho⟩

end Unified.Local16.Strong

#check @Unified.Local16.Strong.white_series_above
#print axioms Unified.Local16.Strong.white_series_above
#check @Unified.Local16.Strong.marked_series_above
#print axioms Unified.Local16.Strong.marked_series_above
#check @Unified.Local16.Strong.white_series_sample
#print axioms Unified.Local16.Strong.white_series_sample
#check @Unified.Local16.Strong.marked_series_sample
#print axioms Unified.Local16.Strong.marked_series_sample
