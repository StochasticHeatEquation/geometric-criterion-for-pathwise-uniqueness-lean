import Actual.SeriesStable
import Actual.SeriesCoupled
import Actual.OrderedLimit
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Tight.Series
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open ProbabilityTheory PathSpace Driven
variable {I : Type} [Countable I]

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    (M : I → FiniteMeasure ℝ) {j : ℕ → ℕ} (hp : ∀ n, 0 < j n) (hj : Tendsto j atTop atTop)

def fields (Q : Measure (Ω × Bundle I)) (i : I) : Enlarged Q → Space :=
  Prod.fst ∘ coord i ∘ newState Q

include hj in
theorem stable_family (D : MarkedPRM δ P F) (b : Scheme δ.val)
    (hg : 1/δ.val ≤ γ) (hg' : γ < 1) :
    ∃ (φ : ℕ → ℕ) (Q : Measure (Ω × Bundle I)) (_ : IsProbabilityMeasure Q)
      (B : MarkedPRM δ (enlarged Q) (jointFiltration Q F)) (X : I → Paths.Process (Enlarged Q)),
      StrictMono φ ∧ MeasurePreserving (old Q) (enlarged Q) P ∧
      (∀ t, (F t).comap (old Q) ≤ jointFiltration Q F t) ∧
      B.N = D.N ∘ old Q ∧ (∀ A, B.count A = D.count A ∘ old Q) ∧
      TendstoInDistribution
        (fun n => pack D (truncated δ (hp (φ n))) M b (hp (φ n)) (stable_range δ hg hg')) atTop
        (fun z => ((newState Q z).1,stable B z)) (fun _ => P) (enlarged Q) ∧
      (∀ i, path (display (fields Q i)) = fields Q i ∧
        MarkedPath B b γ (M i) (X i) (display (fields Q i))) ∧
      ∀ᵐ ω ∂enlarged Q, OrderedPaths M X ω := by
  obtain ⟨φ,Q,hQ,B,hφ,hq,_,he,hc,law⟩ := stable_series D M hp hj b hg hg'
  obtain ⟨X,hx,ho⟩ := ordered_marked (fun _ => D) M (j:=j ∘ φ) (fun n => hp (φ n))
    (hj.comp hφ.tendsto_atTop) (fields Q) (fun i => all_visible i Q F) B b hg hg' law
  exact ⟨φ,Q,hQ,B,X,hφ,keeps hq,embed_old Q F,he,hc,law,hx,ho⟩

include hj in
theorem gaussian_family [Nonempty I] (W : WhiteNoise P F) (b : Scheme 2)
    (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1) :
    ∃ (φ : ℕ → ℕ) (Q : Measure (Ω × Bundle I)) (_ : IsProbabilityMeasure Q)
      (V : WhiteNoise (enlarged Q) (jointFiltration Q F)) (X : I → Paths.Process (Enlarged Q)),
      StrictMono φ ∧ MeasurePreserving (old Q) (enlarged Q) P ∧
      (∀ t, (F t).comap (old Q) ≤ jointFiltration Q F t) ∧
      (∀ A, V.value A = W.value A ∘ old Q) ∧
      TendstoInDistribution
        (fun n => pack (madeDriver auxiliaryIndex) (atomic auxiliaryIndex (hp (φ n)))
          M b (hp (φ n)) (white_range hg hg')) atTop
        (fun z => ((newState Q z).1,white V z)) (fun _ => sourceLaw auxiliaryIndex) (enlarged Q) ∧
      (∀ i, path (display (fields Q i)) = fields Q i ∧
        WhitePath V b γ (M i) (X i) (display (fields Q i))) ∧
      ∀ᵐ ω ∂enlarged Q, OrderedPaths M X ω := by
  let A := madeDriver auxiliaryIndex
  obtain ⟨φ,Q,hQ,V,hφ,hq,hf,he,law⟩ := prescribed_series W (fun _ => A) M hp hj b hg hg'
  obtain ⟨X,hx,ho⟩ := ordered_white (fun _ => A) M (j:=j ∘ φ) (fun n => hp (φ n))
    (hj.comp hφ.tendsto_atTop) (fields Q) (fun i => all_visible i Q F) V b hg hg' law
  exact ⟨φ,Q,hQ,V,X,hφ,hq,hf,he,law,hx,ho⟩

end SHEClosed.Actual.Tight.Series
