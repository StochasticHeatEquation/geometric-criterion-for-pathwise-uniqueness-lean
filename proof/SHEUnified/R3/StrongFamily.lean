import SHEUnified.R3.GlobalDynamics
import SHEUnified.R3.RightObservation

open MeasureTheory Set Filter Topology Unified.Theory14 Unified.Theory14.Dual
open scoped NNReal
noncomputable section
namespace SHEUnified.R3

/-- A supplied profile is read only on D. All reported fields vanish off D. -/
abbrev Start (D : Finset ℤ) := {f : ℤ → ℝ // ∀ i ∈ D, 0 ≤ f i}
abbrev ChainField (Ω : Type) := ℝ≥0 × Ω → ℤ → ℝ

variable {D : Finset ℤ} {Ω : Type} [m : MeasurableSpace Ω]
    {P : Measure Ω} {F : Filtration ℝ≥0 m} {L : Model D}
    {N : ℤ → Ω → Measure Raw}

/-- Simultaneous construction on the same Poisson record. There is one
full event for all initial profiles, all times and all comparisons.
The moment estimate concerns the very same progressively measurable V. -/
structure StrongFamily (L : Model D) (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (N : ℤ → Ω → Measure Raw) (V W : Start D → ChainField Ω) : Prop where
  initial : ∀ x ω, ∀ i ∈ D, V x (0,ω) i = x.val i
  nonnegative : ∀ x p i, 0 ≤ V x p i ∧ 0 ≤ W x p i
  exterior : ∀ x p, ∀ i ∉ D, V x p i = 0 ∧ W x p i = 0
  adapted : ∀ x (t : ℝ≥0), Measurable[F t] (fun ω => V x (t,ω))
  joint : ∀ x, Measurable (V x)
  progressive : ∀ x, IsProgressive F (fun t ω => V x (t,ω))
  predictable : ∀ x, Measurable[F.predictable] (W x)
  paths : ∀ᵐ ω ∂P, (∀ x : Start D, GlobalDynamics L N x.val (V x) (W x) ω) ∧
    ∀ x y : Start D, (∀ i ∈ D, x.val i ≤ y.val i) →
      ∀ t : ℝ≥0, ∀ i : ℤ, V x (t,ω) i ≤ V y (t,ω) i
  mean : ∀ x (t : ℝ≥0), Integrable (fun ω => mass L (V x (t,ω))) P ∧
    (∫ ω, mass L (V x (t,ω)) ∂P) ≤ mass L x.val

theorem diagonal_initial {f : ℤ → ℝ} (A : LayerFamily L P F N f) (k : ℕ → ℕ)
    (init : ∀ T n ω, ∀ i ∈ D, A.X T n (0,ω) i = f i) (ω : Ω) (i : ℤ) (hi : i ∈ D) :
    diagonalPost A k (0,ω) i = f i := by
  unfold diagonalPost
  exact readField_value hi ((A.chain 0 0).initial i hi)
    (Eventually.of_forall fun n => init n (k n) ω i hi)

theorem family_from_stable [IsProbabilityMeasure P] (C : CommonDriver L P F N)
    (A : ∀ x : Start D, LayerFamily L P F N x.val) (k : Start D → ℕ → ℕ)
    (init : ∀ x T n ω, ∀ i ∈ D, (A x).X T n (0,ω) i = x.val i)
    (right : ∀ x (T : ℝ≥0) n ω t, ∀ i ∈ D,
      ContinuousWithinAt (fun s => (A x).X T n (s,ω) i) (Ici t) t)
    (stable : ∀ᵐ ω ∂P, ∀ x, StableRecord (A x) (k x) ω) :
    StrongFamily L P F N (fun x => diagonalPost (A x) (k x))
      (fun x => diagonalPre (A x) (k x)) where
  initial x := diagonal_initial (A x) (k x) (init x)
  nonnegative x := diagonal_nonnegative (A x) (k x)
  exterior x p _ hi := diagonal_outside (A x) (k x) p hi
  adapted x := (diagonal_observed (A x) (k x)).1
  joint x := (diagonal_progressive (A x) (k x) (right x)).1
  progressive x := (diagonal_progressive (A x) (k x) (right x)).2
  predictable x := (diagonal_observed (A x) (k x)).2
  paths := by
    filter_upwards [stable] with ω h
    exact ⟨fun x => diagonal_dynamics (h x),fun x y => global_order (h x) (h y)⟩
  mean x := global_mean C (stable.mono fun _ h => h x)

end SHEUnified.R3
