import TriHeatOut
import G19TriangleRecovery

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
def admissible (h : RootAux.Admissible a γ) : Admissible a γ :=
  ⟨h.lower,h.upper,h.power,h.sub⟩

/-- The finite-stage residual is the only additional input to reconstruct
the weak increment on the larger filtration using the same rectangles. -/
theorem WhiteLimit.recover_frozen {W : WhiteNoise P F}
    {A B : WhiteNoise (twice P) (productF P F)}
    {A' B' : WhiteNoise (prob Q₀) (jointF Q₀ F)}
    (l : WhiteLimit A B γ μ (Inclusion.process (Triangle.first P) Z)
      (Inclusion.field (Triangle.first P) u) V₀ Q₀ φ A' B')
    (s : Gaussian.WeakSolution W γ μ Z u)
    (sl : Gaussian.WeakSolution A γ μ (Inclusion.process (Triangle.first P) Z)
      (Inclusion.field (Triangle.first P) u))
    (hb : ∀ C, B.value C = W.value C ∘ Triangle.second P)
    (q : Approx (.white B) (whiteParam s) ν (Inclusion.field (Triangle.first P) u) V₀)
    (res : RationalResidual (twice P) ν (fun i => path (V₀ (φ i)))
      (fun i f => rampAt (stageWhite l.obs (admissible (whiteParam s)) B i) f)) :
    Layers P F 2 γ μ Z u Q₀ ∧ ∃ D : WhiteNoise (prob Q₀) (wideF Q₀ F),
      (∀ C, D.value C = B'.value C) ∧ ∃ Y,
      Paths.WeakData (prob Q₀) (wideF Q₀ F) 2 ν Y (difference Q₀) ∧
      ∃ pg : Paths.PredictableField (wideF Q₀ F).predictable
          (Triangle.source 2 γ (Inclusion.field (lowerSide P Q₀) u) (difference Q₀)),
        ∀ f, ∀ hf : Gaussian.IsTest f, Gaussian.WeakIdentity D 1 ν Y
          (Triangle.source 2 γ (Inclusion.field (lowerSide P Q₀) u) (difference Q₀)) pg f hf := by
  obtain ⟨r,D,hd,rw⟩ := l.frozen s sl hb q
  exact ⟨r,D,hd,white_increment (wide_observation l.obs) (admissible (whiteParam s))
    (B:=B) (W:=D) (idx:=address) (δ:=ν) (fun _ => white_record B) rw res⟩

/-- All mark-test families are obtained from the physical prelimit PRM.
Only the prelimit averaged equation is needed in addition. -/
theorem MarkedLimit.recover_frozen {δ : Stable.Index} {D : MarkedPRM δ P F}
    {A B : MarkedPRM δ (twice P) (productF P F)}
    {A' B' : MarkedPRM δ (prob Q₀) (jointF Q₀ F)}
    (l : MarkedLimit A B γ μ (Inclusion.process (Triangle.first P) Z)
      (Inclusion.field (Triangle.first P) u) V₀ Q₀ φ A' B')
    (s : Stable.LocalWeakSolution D γ μ Z u)
    (sl : Stable.LocalWeakSolution A γ μ (Inclusion.process (Triangle.first P) Z)
      (Inclusion.field (Triangle.first P) u))
    (hb : B.N = D.N ∘ Triangle.second P)
    (q : Approx (.marked B) (markedParam s) ν (Inclusion.field (Triangle.first P) u) V₀)
    (res : ∀ I : ℕ → ℝ≥0 → Test → Twice P → ℝ,
      (∀ i, MarkTests B ((constants (markedParam s)).stageField (increasing φ i)
        (Inclusion.field (Triangle.first P) u) (V₀ (φ i))) (I i)) →
      RationalResidual (twice P) ν (fun i => path (V₀ (φ i))) (fun i f => rampAt (I i) f)) :
    Layers P F δ.val γ μ Z u Q₀ ∧ ∃ E : MarkedPRM δ (prob Q₀) (wideF Q₀ F),
      E.N = B'.N ∧ ∃ Y,
      Paths.WeakData (prob Q₀) (wideF Q₀ F) δ.val ν Y (difference Q₀) ∧
      ∀ f, Gaussian.IsTest f → Stable.LocalIdentity E 1 ν Y
          (Triangle.source δ.val γ (Inclusion.field (lowerSide P Q₀) u) (difference Q₀)) f := by
  obtain ⟨r,E,he,rd⟩ := l.frozen s sl hb q
  obtain ⟨I,hi⟩ := stageMarks l.obs (admissible (markedParam s)) B
  exact ⟨r,E,he,marked_increment (wide_observation l.obs) (admissible (markedParam s))
    (B:=B) (D:=E) (idx:=address) (δ:=ν) (fun _ => stable_record B) rd hi (res I hi)⟩

end SHEUnified.TriHeat
end
