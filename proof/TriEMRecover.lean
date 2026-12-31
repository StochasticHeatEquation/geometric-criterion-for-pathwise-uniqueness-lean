import TriEMResidual

open MeasureTheory Set Filter SheTheorem Unified Unified.Local16
open SHEClosed.Actual.Tight
open SHEUnified.Group19.Triangle.Slab
open Group02.RegDensity ClockRoot
open scoped NNReal ENNReal Topology Unified.Conv
noncomputable section
namespace SHEUnified.TriHeat
set_option maxHeartbeats 1000000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {a γ : ℝ} {T k : ℕ} {μ ν : FiniteMeasure ℝ} {u v : Paths.Field Ω}
    {Z : Paths.Process Ω} {d b : ClockRoot.Driver P F a}
    {N : ℝ≥0 → Ω → Conv.Space} {h : RootAux.Admissible a γ}

open SHEClosed.Actual SHEClosed.Actual.PathSpace SHEClosed.Actual.Limit
open SHEUnified.Group19.Triangle
open ProbabilityTheory TopologicalSpace
variable {V : ℕ → Paths.Field Ω} {Q : Measure (Ω × Space)} [IsProbabilityMeasure Q]

open Unified.Stable SHEUnified.Group19
open scoped Range

variable {Q₀ : Measure (Twice P × Space)} [IsProbabilityMeasure Q₀]
    {V₀ : ℕ → Paths.Field (Twice P)} {φ : ℕ → ℕ}


open Unified.Mild

/-- Keep the very same widened PRM both for the count records and for the
local weak identity. This supplies a single witness to both downstream uses. -/
theorem MarkedLimit.recover_marked_record {δ : Stable.Index} {D : MarkedPRM δ P F}
    {A B : MarkedPRM δ (twice P) (productF P F)}
    {A' B' : MarkedPRM δ (prob Q₀) (jointF Q₀ F)}
    (l : MarkedLimit A B γ μ (Inclusion.process (Triangle.first P) Z)
      (Inclusion.field (Triangle.first P) u) V₀ Q₀ φ A' B')
    (s : Stable.LocalWeakSolution D γ μ Z u)
    (sl : Stable.LocalWeakSolution A γ μ (Inclusion.process (Triangle.first P) Z)
      (Inclusion.field (Triangle.first P) u))
    (hb : B.N = D.N ∘ Triangle.second P)
    (q : Approx (.marked B) (markedParam s) ν (Inclusion.field (Triangle.first P) u) V₀) :
    Layers P F δ.val γ μ Z u Q₀ ∧ ∃ E : MarkedPRM δ (prob Q₀) (wideF Q₀ F),
      E.N = B'.N ∧ StableRecord E address (Limit.stable B ∘ old Q₀) ∧ ∃ Y,
      Paths.WeakData (prob Q₀) (wideF Q₀ F) δ.val ν Y (difference Q₀) ∧
      ∀ f, Gaussian.IsTest f → Stable.LocalIdentity E 1 ν Y
          (Triangle.source δ.val γ (Inclusion.field (lowerSide P Q₀) u) (difference Q₀)) f := by
  obtain ⟨r,E,he,rd⟩ := l.frozen s sl hb q
  obtain ⟨I,hi⟩ := stageMarks l.obs (admissible (markedParam s)) B
  have res := marked_rationalResidual (Group02.RegDensity.pred (marked_lower sl)) q φ I hi
  exact ⟨r,E,he,rd,marked_increment (wide_observation l.obs) (admissible (markedParam s))
    (B:=B) (D:=E) (idx:=address) (δ:=ν) (fun _ => stable_record B) rd hi res⟩

/-- The frozen two-noise construction on the marked branch. The prelimit
averaged equation follows from its mild stage, with no residual hypothesis. -/
theorem MarkedLimit.recover_marked {δ : Stable.Index} {D : MarkedPRM δ P F}
    {A B : MarkedPRM δ (twice P) (productF P F)}
    {A' B' : MarkedPRM δ (prob Q₀) (jointF Q₀ F)}
    (l : MarkedLimit A B γ μ (Inclusion.process (Triangle.first P) Z)
      (Inclusion.field (Triangle.first P) u) V₀ Q₀ φ A' B')
    (s : Stable.LocalWeakSolution D γ μ Z u)
    (sl : Stable.LocalWeakSolution A γ μ (Inclusion.process (Triangle.first P) Z)
      (Inclusion.field (Triangle.first P) u))
    (hb : B.N = D.N ∘ Triangle.second P)
    (q : Approx (.marked B) (markedParam s) ν (Inclusion.field (Triangle.first P) u) V₀) :
    Layers P F δ.val γ μ Z u Q₀ ∧ ∃ E : MarkedPRM δ (prob Q₀) (wideF Q₀ F),
      E.N = B'.N ∧ ∃ Y,
      Paths.WeakData (prob Q₀) (wideF Q₀ F) δ.val ν Y (difference Q₀) ∧
      ∀ f, Gaussian.IsTest f → Stable.LocalIdentity E 1 ν Y
          (Triangle.source δ.val γ (Inclusion.field (lowerSide P Q₀) u) (difference Q₀)) f := by
  exact l.recover_frozen s sl hb q
    (marked_rationalResidual (Group02.RegDensity.pred (marked_lower sl)) q φ)

end SHEUnified.TriHeat
end
