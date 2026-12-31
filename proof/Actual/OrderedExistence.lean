import Actual.OrderedJoint
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Tight.Series
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open ProbabilityTheory PathSpace Driven
variable {I : Type} [Countable I]

variable (M : I → FiniteMeasure ℝ)

/-- A single input and ordered paths for any countable family of starts.
The zero measure is allowed. The conclusion includes regularized coefficients. -/
theorem stable_ordered (δ : Index) (b : Scheme δ.val) (hg : 1/δ.val ≤ γ) (hg' : γ < 1) :
    ∃ (Λ : Type) (_ : MeasurableSpace Λ) (R : Measure Λ) (_ : IsProbabilityMeasure R)
      (H : Filtration ℝ≥0 (inferInstance : MeasurableSpace Λ)) (_ : H.IsComplete R) (_ : H.IsRightContinuous)
      (D : MarkedPRM δ R H) (X : I → Paths.Process Λ) (u : I → Paths.Field Λ),
      (∀ i, MarkedPath D b γ (M i) (X i) (u i)) ∧ ∀ᵐ ω ∂R, OrderedPaths M X ω := by
  let j := fun n : ℕ => n+2
  have hp : ∀ n, 0 < j n := fun _ => Nat.succ_pos _
  have hj : StrictMono j := fun _ _ h => Nat.add_lt_add_right h 2
  obtain ⟨_,Q,hQ,D,X,_,_,_,_,_,_,hx,ho⟩ :=
    stable_family M hp hj.tendsto_atTop (madeDriver δ) b hg hg'
  exact ⟨Enlarged Q,inferInstance,enlarged Q,inferInstance,jointFiltration Q (sourceFiltration δ),
    inferInstance,inferInstance,D,X,fun i => display (fields Q i),fun i => (hx i).2,ho⟩

/-- One white noise for the full family. Padding with zero also handles
the empty index type without assuming a probability space or driver. -/
theorem gaussian_ordered (b : Scheme 2) (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1) :
    ∃ (Λ : Type) (_ : MeasurableSpace Λ) (R : Measure Λ) (_ : IsProbabilityMeasure R)
      (H : Filtration ℝ≥0 (inferInstance : MeasurableSpace Λ)) (_ : H.IsComplete R) (_ : H.IsRightContinuous)
      (W : WhiteNoise R H) (X : I → Paths.Process Λ) (u : I → Paths.Field Λ),
      (∀ i, WhitePath W b γ (M i) (X i) (u i)) ∧ ∀ᵐ ω ∂R, OrderedPaths M X ω := by
  let j := fun n : ℕ => n+2
  have hp : ∀ n, 0 < j n := fun _ => Nat.succ_pos _
  have hj : StrictMono j := fun _ _ h => Nat.add_lt_add_right h 2
  let A := madeDriver auxiliaryIndex
  let N : Option I → FiniteMeasure ℝ := fun o => o.elim 0 M
  obtain ⟨φ,ν,W,hφ,h,law⟩ := gaussian_series (fun _ => A) N hp hj.tendsto_atTop b hg hg'
  let Z := fun i : Option I => Prod.fst ∘ coord i ∘ read ν
  obtain ⟨X,hx,ho⟩ := ordered_white (fun _ => A) N (j:=j ∘ φ) (fun n => hp (φ n))
    (hj.comp hφ).tendsto_atTop Z (fun i => (h i).visible) W b hg hg' law
  refine ⟨Sample ν,inferInstance,prob ν,inferInstance,filtration ν,inferInstance,inferInstance,W,
    fun i => X (some i),fun i => display (Z (some i)),fun i => (hx (some i)).2,?_⟩
  exact ho.mono fun _ h i j => h (some i) (some j)

theorem stable_ordered_power (δ : Index) (hg : 1/δ.val ≤ γ) (hg' : γ < 1) :
    ∃ (Λ : Type) (_ : MeasurableSpace Λ) (R : Measure Λ) (_ : IsProbabilityMeasure R)
      (H : Filtration ℝ≥0 (inferInstance : MeasurableSpace Λ)) (_ : H.IsComplete R) (_ : H.IsRightContinuous)
      (D : MarkedPRM δ R H) (X : I → Paths.Process Λ) (u : I → Paths.Field Λ),
      (∀ i, LocalWeakSolution D γ (M i) (X i) (u i) ∧ Paths.PathData R H δ.val (M i) (X i) (u i) ∧
        (M i ≠ 0 → LocalSolution D γ (M i) (X i) (u i))) ∧ ∀ᵐ ω ∂R, OrderedPaths M X ω := by
  obtain ⟨Λ,l,R,hR,H,hC,hr,D,X,u,h,ho⟩ := stable_ordered M δ .power hg hg'
  exact ⟨Λ,l,R,hR,H,hC,hr,D,X,u,fun i => ⟨marked_power_path (h i),
    Regularity.stable_paths (marked_power_path (h i)),marked_original (h i)⟩,ho⟩

theorem gaussian_ordered_power (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1) :
    ∃ (Λ : Type) (_ : MeasurableSpace Λ) (R : Measure Λ) (_ : IsProbabilityMeasure R)
      (H : Filtration ℝ≥0 (inferInstance : MeasurableSpace Λ)) (_ : H.IsComplete R) (_ : H.IsRightContinuous)
      (W : WhiteNoise R H) (X : I → Paths.Process Λ) (u : I → Paths.Field Λ),
      (∀ i, Gaussian.WeakSolution W γ (M i) (X i) (u i) ∧ Paths.PathData R H 2 (M i) (X i) (u i) ∧
        (M i ≠ 0 → Gaussian.Solution W γ (M i) (X i) (u i))) ∧ ∀ᵐ ω ∂R, OrderedPaths M X ω := by
  obtain ⟨Λ,l,R,hR,H,hC,hr,W,X,u,h,ho⟩ := gaussian_ordered M .power hg hg'
  exact ⟨Λ,l,R,hR,H,hC,hr,W,X,u,fun i => ⟨white_power_path (h i),
    Regularity.gaussian_paths (white_power_path (h i)),white_original (h i)⟩,ho⟩

end SHEClosed.Actual.Tight.Series
