import Unified.L15Boundary.RestartProduct
import Unified.Local16.StrongV8Actual

/-! No canonical probability space is imposed on the original solution.
The same reader, law and actual path work for all deterministic cuts. -/

open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified
open Unified.Local16.Strong
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEUnified.PairFive.Restart
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
universe u v

open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open G23.JointLaw (WhiteData MarkedData WhiteLaw MarkedLaw whiteRecord white_meas
  path path_agrees path_meas)
open Group17.StableArray (fullArray fullArray_meas_filtered futureArray futureArray_meas_filtered)

variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {μ : State} {X : Paths.Process Ω} {x : Paths.Field Ω} {γ : ℝ}

/-- A genuine path of the original ambient equation and the actual
future record on that same probability space. -/
structure Physical (P : Measure Ω) (F : Filtration ℝ≥0 m) (r : ℝ≥0)
    (μ : State) (X : Paths.Process Ω) {E : Type} [MeasurableSpace E]
    (N : Ω → E) (ρ : Measure E) (f : Reader E) : Prop where
  exit : Measurable[F r] (X r)
  input : Fresh P (F r) N ρ
  actual : ∀ᵐ w ∂P, ∀ v, (tail r (path μ X w)).val v = X (r+v) w
  graph : ∀ᵐ w ∂P, tail r (path μ X w) = f (X r w,N w)

theorem white_physical {W : WhiteNoise P F} {b : Fixed 2}
    (sol : WhitePath W b.scheme γ μ X x)
    {ρ : Measure WhiteData} {K : Laws WhiteData} [IsMarkovKernel K] {f : Reader WhiteData}
    (family : RepresentsFamily (WhiteLaw.{0} b.regular γ) ρ K f) (r : ℝ≥0) :
    Physical P F r μ X (futureWhite W r) ρ f := by
  let J := Shift.randomWhite W (τ := fun _ => r) (at_stop F r)
  have a : ∀ᵐ w ∂P, ∀ v, (tail r (path μ X w)).val v = X (r+v) w :=
    (path_agrees sol.data).mono fun _ h v => h (r+v)
  refine ⟨sol.data.adapted r,of_events (white_after_events (b := b) sol family r)
    (white_meas J) (white_future W r).1 (white_record_shift W r),a,?_⟩
  filter_upwards [a,white_restart_all (b := b) sol family r] with w h e
  exact Subtype.ext (funext fun v => (h v).trans (e v))

theorem marked_physical {δ : Stable.Index} {D : Stable.MarkedPRM δ P F} {b : Fixed δ.val}
    (sol : MarkedPath D b.scheme γ μ X x)
    {ρ : Measure MarkedData} {K : Laws MarkedData} [IsMarkovKernel K] {f : Reader MarkedData}
    (family : RepresentsFamily (MarkedLaw.{0} (α := δ) b.regular γ) ρ K f) (r : ℝ≥0) :
    Physical P F r μ X (futureArray D r) ρ f := by
  let J := Shift.randomPRM D (τ := fun _ => r) (at_stop F r)
  have a : ∀ᵐ w ∂P, ∀ v, (tail r (path μ X w)).val v = X (r+v) w :=
    (path_agrees sol.data).mono fun _ h v => h (r+v)
  refine ⟨sol.data.adapted r,of_events (marked_after_events (b := b) sol family r)
    (fullArray_meas_filtered J .all) (futureArray_meas_filtered D r) (marked_record_shift D r),
    a,?_⟩
  filter_upwards [a,marked_restart_all (b := b) sol family r] with w h e
  exact Subtype.ext (funext fun v => (h v).trans (e v))

/-- The family is selected before the probability basis, solution,
initial measure, cut and edit. -/
theorem white_family (b : Fixed 2) (h : Unified.Local16.RootAux.Admissible 2 γ) :
    ∃ (ρ : Measure WhiteData) (_ : IsProbabilityMeasure ρ)
      (K : Laws WhiteData) (_ : IsMarkovKernel K) (f : Reader WhiteData),
      RepresentsFamily (WhiteLaw.{0} b.regular γ) ρ K f ∧
      ∀ {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
        {μ : State} {X : Paths.Process Ω} {x : Paths.Field Ω} {W : WhiteNoise P F},
        WhitePath W b.scheme γ μ X x →
          ∀ r, Physical P F r μ X (futureWhite W r) ρ f := by
  obtain ⟨ρ,pr,K,km,f,hf,_⟩ := strong_regularization_white.{u} b h
  exact ⟨ρ,pr,K,km,f,hf,fun sol r => white_physical (b := b) sol hf r⟩

theorem marked_family (δ : Stable.Index) (b : Fixed δ.val)
    (h : Unified.Local16.RootAux.Admissible δ.val γ) :
    ∃ (ρ : Measure MarkedData) (_ : IsProbabilityMeasure ρ)
      (K : Laws MarkedData) (_ : IsMarkovKernel K) (f : Reader MarkedData),
      RepresentsFamily (MarkedLaw.{0} (α := δ) b.regular γ) ρ K f ∧
      ∀ {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
        {μ : State} {X : Paths.Process Ω} {x : Paths.Field Ω} {D : Stable.MarkedPRM δ P F},
        MarkedPath D b.scheme γ μ X x →
          ∀ r, Physical P F r μ X (futureArray D r) ρ f := by
  obtain ⟨ρ,pr,K,km,f,hf,_⟩ := strong_regularization_marked.{u} δ b h
  exact ⟨ρ,pr,K,km,f,hf,fun sol r => marked_physical (b := b) sol hf r⟩

end SHEUnified.PairFive.Restart
