import Unified.Theory05.LevyGram
import Unified.Theory05.LevyGaussian

noncomputable section
namespace Theory05.Levy
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {d : ℕ} {M : Fin d → ℝ≥0 → Ω → ℝ} {B : Fin d → NoiseSet}

/-- The local exponential is the remaining stochastic calculus input.
The test functions are indicators of Borel space-time sets, with no disjointness constraint. -/
structure WhiteTests (M : Fin d → ℝ≥0 → Ω → ℝ) (B : Fin d → NoiseSet)
    (F : Filtration ℝ≥0 m) (P : Measure Ω) : Prop where
  adapted : ∀ i, Adapted F (M i)
  exp_local : ∀ c, Locally (fun Y => Martingale Y F P) F
    (fourier (project M c) (quad (clock B) c)) P

theorem WhiteTests.joint (h : WhiteTests M B F P) : Joint M (clock B) F P :=
  joint_of_local h.adapted (clock_mono B) h.exp_local

theorem white_event (h : WhiteTests M B F P) (c : Fin d → ℝ) {s t : ℝ≥0}
    (hst : s ≤ t) {A : Set Ω} (ha : MeasurableSet[F s] A) :
    (∫ ω in A, phase (∑ i, c i * (M i t ω - M i s ω)) ∂P) =
      (P.real A : ℂ) * normal (gram (fun i => window (B i) s t) c) := by
  rw [← window_variance B c hst]
  exact joint_event h.joint c hst ha

theorem white_gaussian (h : WhiteTests M B F P) (c : Fin d → ℝ) {s t : ℝ≥0}
    (hst : s ≤ t) {A : Set Ω} (ha : MeasurableSet[F s] A) :
    ∃ v : ℝ≥0, (v : ℝ) = gram (fun i => window (B i) s t) c ∧
      (P.restrict A).map (increment M c s t) = P A • gaussianReal 0 v :=
  ⟨⟨_,variance_nonneg h.joint c hst⟩,window_variance B c hst,joint_gaussian h.joint h.adapted c hst ha⟩

def windowSum (B : Fin d → NoiseSet) (c : ℕ → Fin d → ℝ) (t : ℕ → ℝ≥0) (n : ℕ) :=
  ∑ k ∈ Finset.range n, gram (fun i => window (B i) (t k) (t (k+1))) (c k)

variable {t : ℕ → ℝ≥0}

theorem window_sum (B : Fin d → NoiseSet) (c : ℕ → Fin d → ℝ) (ht : Monotone t) (n : ℕ) :
    pathVar (clock B) c t n = windowSum B c t n :=
  Finset.sum_congr rfl fun k _ => window_variance B (c k) (ht (Nat.le_succ k))

theorem white_path (h : WhiteTests M B F P) (c : ℕ → Fin d → ℝ) (ht : Monotone t) (n : ℕ) :
    P[fun ω => phase (∑ k ∈ Finset.range n, ∑ i, c k i * (M i (t (k+1)) ω - M i (t k) ω))
      | F (t 0)] =ᵐ[P] fun _ => normal (windowSum B c t n) := by
  rw [← window_sum B c ht n]
  exact joint_path h.joint c ht n

theorem white_path_gaussian (h : WhiteTests M B F P) (c : ℕ → Fin d → ℝ)
    (ht : Monotone t) (n : ℕ) {A : Set Ω} (ha : MeasurableSet[F (t 0)] A) :
    ∃ v : ℝ≥0, (v : ℝ) = windowSum B c t n ∧
      (P.restrict A).map (pathSum M c t n) = P A • gaussianReal 0 v := by
  rw [← window_sum B c ht n]
  exact joint_path_gaussian h.joint h.adapted c ht n ha

#print axioms white_event
#print axioms white_path
#print axioms white_path_gaussian
end Theory05.Levy
