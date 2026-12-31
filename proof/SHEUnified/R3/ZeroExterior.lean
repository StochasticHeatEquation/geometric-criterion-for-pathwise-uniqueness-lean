import SHEUnified.R3.OrderedScan
import SHEUnified.CoordinateTransfer

open MeasureTheory Set Filter Topology Unified.Theory14 Unified.Theory14.Dual
open Unified.Theory14.Candidates
open scoped NNReal
noncomputable section
namespace SHEUnified.R3

variable {D : Finset ℤ} {L : Model D}

/-- The auxiliary profiles used by the simulation can store arbitrary
entries outside D. The physical deterministic flow is extended by zero. -/
def killedFlow (L : Model D) (t : ℝ≥0) (x : Profile) (i : ℤ) : ℝ :=
  if i ∈ D then Killed.move L t x i else 0

theorem flow_inside (L : Model D) (t : ℝ≥0) (x : Profile) (i : ℤ) (hi : i ∈ D) :
    killedFlow L t x i = Killed.move L t x i := if_pos hi

theorem flow_drift (L : Model D) (t : ℝ≥0) (x : Profile) (i : ℤ) (hi : i ∈ D) :
    rawDrift L (killedFlow L t x) i = rawDrift L (Killed.move L t x) i :=
  domain_drift_eq (flow_inside L t x) hi

theorem flow_add (L : Model D) (s t : ℝ≥0) (x : Profile) :
    killedFlow L (s + t) x = killedFlow L t (killedFlow L s x) := by
  funext i
  by_cases hi : i ∈ D
  · rw [flow_inside L _ _ i hi,flow_inside L _ _ i hi,Killed.move_add]
    have he := flow_inside L s x
    exact le_antisymm
      (domain_move L t (x := Killed.move L s x) (y := killedFlow L s x)
        (fun j hj => (he j hj).symm.le) i hi)
      (domain_move L t (x := killedFlow L s x) (y := Killed.move L s x)
        (fun j hj => (he j hj).le) i hi)
  · simp only [killedFlow,ite_eq_right hi]

theorem flow_order (L : Model D) (t : ℝ≥0) {x y : Profile} (h : ∀ i ∈ D, x i ≤ y i) :
    killedFlow L t x ≤ killedFlow L t y := by
  intro i
  by_cases hi : i ∈ D
  · rw [flow_inside L _ _ i hi,flow_inside L _ _ i hi]
    exact domain_move L t (x := x) (y := y) h i hi
  · simp [killedFlow,hi]

/-- Physical flow, with both the integral equation at the initial
endpoint and the differential form in the open positive half-line. -/
structure DeterministicLaw (L : Model D) (φ : ℝ≥0 → Profile → Profile) : Prop where
  joint : Continuous (Function.uncurry φ)
  initial : ∀ x, Nonneg D x → ∀ i ∈ D, φ 0 x i = x i
  zeroExterior : ∀ t x, ∀ i ∉ D, φ t x i = 0
  positive : ∀ t x, Nonneg D x → ∀ i, 0 ≤ φ t x i
  semigroup : ∀ s t x, φ (s + t) x = φ t (φ s x)
  order : ∀ t x y, (∀ i ∈ D, x i ≤ y i) → φ t x ≤ φ t y
  massBound : ∀ t x, Nonneg D x → mass L (φ t x) ≤ mass L x
  integral : ∀ t x, Nonneg D x → ∀ i ∈ D,
    Integrable (fun u => rawDrift L (φ u x) i) (dt t) ∧
    φ t x i = x i + ∫ u, rawDrift L (φ u x) i ∂dt t
  derivative : ∀ x, Nonneg D x → ∀ i ∈ D, ∀ r : ℝ, 0 < r →
    HasDerivAt (fun u : ℝ => φ u.toNNReal x i) (rawDrift L (φ r.toNNReal x) i) r

theorem deterministic_law (L : Model D) : DeterministicLaw L (killedFlow L) := by
  refine ⟨?_,?_,?_,?_,flow_add L,fun t _ _ h => flow_order L t h,?_,?_,?_⟩
  · apply continuous_pi
    intro i
    by_cases hi : i ∈ D
    · simp only [Function.uncurry,killedFlow,ite_eq_left hi]
      exact (continuous_apply i).comp (Killed.move_joint L)
    · simp only [Function.uncurry,killedFlow,ite_eq_right hi]
      exact continuous_const
  · intro x hx i hi
    rw [flow_inside L _ _ i hi,Killed.move_zero L x hx]
  · intro t x i hi
    exact if_neg hi
  · intro t x _ i
    by_cases hi : i ∈ D
    · rw [flow_inside L _ _ i hi]
      exact Killed.move_pos L t x i hi
    · simp [killedFlow,hi]
  · intro t x hx
    have h : DomainLE D (killedFlow L t x) (Killed.move L t x) :=
      fun i hi => (flow_inside L t x i hi).le
    exact (domain_mass L h).trans (Killed.move_mass L t x hx)
  · intro t x hx i hi
    have he : (fun u => rawDrift L (killedFlow L u x) i) =
        (fun u => rawDrift L (Killed.move L u x) i) :=
      funext fun u => flow_drift L u x i hi
    rw [he,flow_inside L t x i hi]
    exact ⟨Killed.integrable L t x i,Killed.coordinate L t x hx i hi⟩
  · intro x _ i hi r hr
    rw [flow_drift L _ x i hi]
    simpa only [killedFlow,ite_eq_left hi] using Killed.derivative L x i hi r hr

end SHEUnified.R3
