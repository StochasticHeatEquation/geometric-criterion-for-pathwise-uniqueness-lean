import Unified.Theory10.Source
import Unified.Theory10.Energy

open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace SHEUnified.R2
open Unified Unified.Theory10 Unified.Stable Unified.Tail

/-- Absolute time after a deterministic cut. The boundary mark belongs
to the preceding solution. -/
def afterCut
    {Ω : Type*} (s : ℝ≥0) (u : ℝ≥0 → Ω → ℝ → ℝ) (t : ℝ≥0) (ω : Ω) (y : ℝ) :=
  if s < t then u t ω y else 0

theorem after_cut_predictable
    {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} (s : ℝ≥0)
    {u : ℝ≥0 → Ω → ℝ → ℝ} (hp : PredictableField F u) :
    PredictableField F (afterCut s u) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have ht : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => p.1.1) :=
    (Picard.predictable_time (F := F)).comp measurable_fst
  exact Measurable.ite (measurableSet_lt (measurable_const (a := s)) ht) hp measurable_const

theorem after_cut_square
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {T : ℝ≥0}
    (s : ℝ≥0) {u : ℝ≥0 → Ω → ℝ → ℝ} (hu : Square P T univ u) :
    Square P T univ (afterCut s u) := by
  filter_upwards [hu] with ω h
  have e : vecTest (afterCut s u) ω =
      (Prod.fst ⁻¹' Ioi s : Set (ℝ≥0 × ℝ)).indicator (vecTest u ω) := by
    funext p
    by_cases hp : s < p.1 <;> simp [vecTest,afterCut,hp]
  rw [e]
  exact h.indicator (measurable_fst measurableSet_Ioi).nullMeasurableSet

def afterSource
    {Ω : Type*} (s : ℝ≥0) (q : Ω × ℝ≥0 × ℝ → ℝ) (p : Ω × ℝ≥0 × ℝ) :=
  if s < p.2.1 then q p else 0

theorem after_source_density
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {T : ℝ≥0} (s : ℝ≥0) {q : Ω × ℝ≥0 × ℝ → ℝ} (hq : Density F P T q) :
    Density F P T (afterSource s q) := by
  refine ⟨Measurable.ite (measurableSet_lt (measurable_const (a := s)) measurable_snd.fst)
    hq.meas measurable_const,?_,?_⟩
  · intro t ht y
    by_cases h : s < t
    · simpa [afterSource,h] using hq.known t ht y
    simp only [afterSource,ite_eq_right h]
    exact measurable_const
  filter_upwards [hq.mass] with ω h
  have e : (fun p : ℝ≥0 × ℝ => afterSource s q (ω,p)) =
      (Prod.fst ⁻¹' Ioi s : Set (ℝ≥0 × ℝ)).indicator (fun p => q (ω,p)) := by
    funext p
    by_cases hp : s < p.1 <;> simp [afterSource,hp]
  rw [e]
  exact h.indicator (measurable_fst measurableSet_Ioi)

theorem after_source_square
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {T : ℝ≥0}
    (s : ℝ≥0) {q : Ω × ℝ≥0 × ℝ → ℝ}
    (hq : ∀ᵐ ω ∂P, MemLp (fun p => q (ω,p)) 2 (box T univ)) :
    ∀ᵐ ω ∂P, MemLp (fun p => afterSource s q (ω,p)) 2 (box T univ) := by
  filter_upwards [hq] with ω h
  have e : (fun p : ℝ≥0 × ℝ => afterSource s q (ω,p)) =
      (Prod.fst ⁻¹' Ioi s : Set (ℝ≥0 × ℝ)).indicator (fun p => q (ω,p)) := by
    funext p
    by_cases hp : s < p.1 <;> simp [afterSource,hp]
  rw [e]
  exact h.indicator (measurable_fst measurableSet_Ioi).nullMeasurableSet

end SHEUnified.R2
