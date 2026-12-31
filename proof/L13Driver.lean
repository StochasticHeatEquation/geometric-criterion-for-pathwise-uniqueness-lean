import L13Domains

/- Adapted continuous coordinates with the increment moments of a
   standard Brownian motion in the given filtration. No restriction on
   the dimension, and the functions need not be in global spatial L². -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
namespace AnyRank
structure Profile where
  width : ℕ
  e : Fin width → ℝ → ℝ
  meas : ∀ i, Measurable (e i)
  uniform : ∃ C : ℝ, 0 ≤ C ∧ ∀ i y, |e i y| ≤ C

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
structure Driver (P : Measure Ω) (F : Filtration ℝ≥0 m) (R : Profile) where
  path : Fin R.width → ℝ≥0 → Ω → ℝ
  continuous : ∀ᵐ ω ∂P, ∀ i, Continuous (fun t => path i t ω)
  adapted : ∀ i, StronglyAdapted F (path i)
  mem : ∀ i s t, s ≤ t → MemLp (path i t - path i s) 2 P
  centered : ∀ i s t (A : Set Ω), s ≤ t → MeasurableSet[F s] A →
    ∫ ω in A, (path i t ω - path i s ω) ∂P = 0
  cov : ∀ i j s t (A : Set Ω), s ≤ t → MeasurableSet[F s] A →
    (∫ ω in A, (path i t ω - path i s ω) * (path j t ω - path j s ω) ∂P) =
      ((t:ℝ)-s) * (P.real A * (if i = j then (1:ℝ) else 0))

end AnyRank
namespace AnyRank.Coordinate
variable (R : Profile) {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    (W : Driver P F R) {s t : ℝ≥0} {A : Set Ω}

def beta (i : Fin R.width) := W.path i
def inc (i : Fin R.width) (s t : ℝ≥0) (ω : Ω) := beta R W i t ω - beta R W i s ω

lemma adapted (i : Fin R.width) : StronglyAdapted F (beta R W i) :=
  W.adapted i

lemma inc_mem (i : Fin R.width) (hst : s ≤ t) : MemLp (inc R W i s t) 2 P :=
  W.mem i s t hst

lemma centered (i : Fin R.width) (hst : s ≤ t) (ha : MeasurableSet[F s] A) :
    ∫ ω in A, inc R W i s t ω ∂P = 0 :=
  W.centered i s t A hst ha

lemma conditional_covariance (i j : Fin R.width) (hst : s ≤ t) (ha : MeasurableSet[F s] A) :
    (∫ ω in A, inc R W i s t ω * inc R W j s t ω ∂P) =
      ((t:ℝ)-s) * (P.real A * (if i = j then (1:ℝ) else 0)) :=
  W.cov i j s t A hst ha
end AnyRank.Coordinate
