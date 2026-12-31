import TriHeatFibres
import TriHeatPositive
import Unified.DotTakeover.StableFullArray
import Unified.CoupleWhiteCodeSets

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


open scoped BoundedContinuousFunction
variable {Y : ℕ → Ω → Space}
    {f₀ : Paths.Field (Twice P)} {A B : Twice P → ArrayR}

variable {Δ : Type*} [n : MeasurableSpace Δ] [StandardBorelSpace Δ]
    {R : Twice P → Δ} {κ : Kernel Ω (Space × Δ)} [IsMarkovKernel κ]

open Group17.StableArray

abbrev WhiteData := ArrayR × (Couple.WhiteIndex → ℝ)
abbrev MarkData := ArrayR × Data .all

def whiteRead (W : WhiteNoise P F) (ω : Ω) : WhiteData :=
  (Limit.white W ω,fun i => Real.sqrt 2 * W.value (Couple.whiteRect i) ω)

def markedRead {δ : Stable.Index} (D : MarkedPRM δ P F) (ω : Ω) : MarkData :=
  (Limit.stable D ω,fullArray D .all ω)

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem whiteRead_meas (W : WhiteNoise P F) : Measurable (whiteRead W) :=
  (white_meas W).prodMk (Measurable.of_eval fun _ => measurable_const.mul (W.measurable _))

theorem markedRead_meas {δ : Stable.Index} (D : MarkedPRM δ P F) : Measurable (markedRead D) :=
  (stable_meas D).prodMk (fullArray_meas_filtered D .all)

theorem WhiteLimit.kernel {W : WhiteNoise P F}
    {A B : WhiteNoise (twice P) (productF P F)}
    {A' B' : WhiteNoise (prob Q₀) (jointF Q₀ F)}
    (l : WhiteLimit A B γ μ (Inclusion.process (Triangle.first P) Z)
      (Inclusion.field (Triangle.first P) u) V₀ Q₀ φ A' B')
    (s : Gaussian.WeakSolution W γ μ Z u)
    (sl : Gaussian.WeakSolution A γ μ (Inclusion.process (Triangle.first P) Z)
      (Inclusion.field (Triangle.first P) u))
    (hb : ∀ C, B.value C = W.value C ∘ Triangle.second P)
    (q : Approx (.white B) (whiteParam s) ν (Inclusion.field (Triangle.first P) u) V₀) :
    ∃ (κ : Kernel Ω (Space × WhiteData)) (_ : IsMarkovKernel κ),
      CausalLimit P F 2 γ u Q₀ (whiteRead B) κ := by
  have layers := (l.frozen s sl hb q).1
  have hs := white_lower sl
  exact layers.disintegrate s.paths.predictable l.joint (l.joint.past hs q)
    (fun i => (tight_from_lower hs q).measurable (φ i)) (whiteRead_meas B)

theorem MarkedLimit.kernel {δ : Stable.Index} {D : MarkedPRM δ P F}
    {A B : MarkedPRM δ (twice P) (productF P F)}
    {A' B' : MarkedPRM δ (prob Q₀) (jointF Q₀ F)}
    (l : MarkedLimit A B γ μ (Inclusion.process (Triangle.first P) Z)
      (Inclusion.field (Triangle.first P) u) V₀ Q₀ φ A' B')
    (s : Stable.LocalWeakSolution D γ μ Z u)
    (sl : Stable.LocalWeakSolution A γ μ (Inclusion.process (Triangle.first P) Z)
      (Inclusion.field (Triangle.first P) u))
    (hb : B.N = D.N ∘ Triangle.second P)
    (q : Approx (.marked B) (markedParam s) ν (Inclusion.field (Triangle.first P) u) V₀) :
    ∃ (κ : Kernel Ω (Space × MarkData)) (_ : IsMarkovKernel κ),
      CausalLimit P F δ.val γ u Q₀ (markedRead B) κ := by
  have layers := (l.frozen s sl hb q).1
  have hs := marked_lower sl
  exact layers.disintegrate s.paths.predictable l.joint (l.joint.past hs q)
    (fun i => (tight_from_lower hs q).measurable (φ i)) (markedRead_meas B)


end SHEUnified.TriHeat
end
