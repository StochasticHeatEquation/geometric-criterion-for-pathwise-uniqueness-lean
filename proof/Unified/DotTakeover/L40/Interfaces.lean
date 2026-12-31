import SHEUnified.Existence
import CriticalBridge
import Unified.CoupleSeparation
import Unified.BridgeDomain

/-!
Public signatures for the component boundaries. A solution always means
the original local test-function formulation, before the density upgrade.
The output has no proof inputs. Every open interval is quantified inside
the event for the chosen deterministic time.
-/
noncomputable section
open MeasureTheory Set Filter Unified SheTheorem SHEClosed.Joint
open scoped NNReal ENNReal Topology
namespace SHEUnified.L40

universe w
local notation "FM" => FiniteMeasure ℝ

def WhiteExists (γ : ℝ) (μ : FM) : Prop :=
  ∃ (S : Type) (m : MeasurableSpace S) (P : Measure S) (_ : IsProbabilityMeasure P)
    (F : Filtration ℝ≥0 m) (_ : F.IsRightContinuous) (_ : F.IsComplete P)
    (W : WhiteNoise P F) (X : Paths.Process S) (u : Paths.Field S),
    Gaussian.WeakSolution W γ μ X u

def JumpExists (a : Stable.Index) (γ : ℝ) (μ : FM) : Prop :=
  ∃ (S : Type) (m : MeasurableSpace S) (P : Measure S) (_ : IsProbabilityMeasure P)
    (F : Filtration ℝ≥0 m) (_ : F.IsRightContinuous) (_ : F.IsComplete P)
    (N : Stable.MarkedPRM a P F) (X : Paths.Process S) (u : Paths.Field S),
    Stable.LocalWeakSolution N γ μ X u

def WhiteSlices (γ : ℝ) (μ : FM) (A : FM → Prop) : Prop :=
  ∀ {S : Type w} [m : MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    (W : WhiteNoise P F) {X : Paths.Process S} {u : Paths.Field S},
    Gaussian.WeakSolution W γ μ X u → ∀ t : ℝ≥0, 0 < t → ∀ᵐ ω ∂P, A (X t ω)

def JumpSlices (a : Stable.Index) (γ : ℝ) (μ : FM) (A : FM → Prop) : Prop :=
  ∀ {S : Type w} [m : MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    (N : Stable.MarkedPRM a P F) {X : Paths.Process S} {u : Paths.Field S},
    Stable.LocalWeakSolution N γ μ X u → ∀ t : ℝ≥0, 0 < t → ∀ᵐ ω ∂P, A (X t ω)

def WhiteUnique (γ : ℝ) (μ : FM) : Prop :=
  ∀ {S : Type w} [m : MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    (W : WhiteNoise P F) {X Y : Paths.Process S} {u v : Paths.Field S},
    Gaussian.WeakSolution W γ μ X u → Gaussian.WeakSolution W γ μ Y v →
    ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω

def JumpUnique (a : Stable.Index) (γ : ℝ) (μ : FM) : Prop :=
  ∀ {S : Type w} [m : MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    (N : Stable.MarkedPRM a P F) {X Y : Paths.Process S} {u v : Paths.Field S},
    Stable.LocalWeakSolution N γ μ X u → Stable.LocalWeakSolution N γ μ Y v →
    ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω

def Represents (ν : FM) (f : ℝ → ℝ≥0) : Prop :=
  Continuous f ∧ (ν : Measure ℝ) = Paths.densityMeasure f

def HasDensity (ν : FM) : Prop := ∃ f, Represents ν f

def OnIntervals (D : ℝ) (f : ℝ → ℝ≥0) : Prop :=
  let Γ := frontier {x | (f x : ℝ) = 0}
  ∀ I : Set ℝ, IsOpen I → I.OrdConnected → (Γ ∩ I).Nonempty →
    dimH (Γ ∩ I) = ENNReal.ofReal D

def OneVersion (D : ℝ) (ν : FM) : Prop := ∃ f, Represents ν f ∧ OnIntervals D f
def AllVersions (D : ℝ) (ν : FM) : Prop :=
  HasDensity ν ∧ ∀ f, Represents ν f → OnIntervals D f

def WhiteCase (γ D : ℝ) (μ : FM) : Prop :=
  WhiteExists γ μ ∧ WhiteSlices.{w} γ μ (AllVersions D) ∧
    (WhiteUnique.{w} γ μ ↔ D ≤ (3-2) / (2 * (1-γ)) - 1)

def JumpCase (a : Stable.Index) (γ D : ℝ) (μ : FM) : Prop :=
  JumpExists a γ μ ∧ JumpSlices.{w} a γ μ (AllVersions D) ∧
    (JumpUnique.{w} a γ μ ↔ D ≤ (3-a.val) / (a.val * (1-γ)) - 1)

def AtIndex (α γ D : ℝ) (ha : 1 < α) (μ : FM) : Prop :=
  if h : α < 2 then JumpCase.{w} ⟨α,ha,h⟩ γ D μ else WhiteCase.{w} γ D μ

/-- Target only. The inputs of the conditional proof below are separate propositions. -/
def PaperTheorem : Prop :=
  ∀ α γ : ℝ, ∀ ha : 1 < α, α ≤ 2 → 1/α ≤ γ → γ < 1 →
    ∃ D : ℝ, 0 < D ∧ D < 1 ∧ ∀ μ : FM, μ ≠ 0 → AtIndex.{w} α γ D ha μ

def origin : FM := ⟨Measure.dirac (0:ℝ), inferInstance⟩

def ReturnBounds {S : Type w} [MeasurableSpace S] (P : Measure S)
    (X : Paths.Process S) (k ρ : ℝ) : Prop :=
  ∃ c C h₀ : ℝ, 0 < c ∧ c ≤ C ∧ 0 < h₀ ∧ h₀ < 1 ∧
    ∀ h : ℝ, 0 < h → h ≤ h₀ →
      let Z := fun ω => h^(-k) * ∫ y, heatKernel h y ∂(X (1-h).toNNReal ω : Measure ℝ)
      let E := ∫ ω, Z ω * Real.exp (-Z ω) ∂P
      c * h^ρ ≤ E ∧ E ≤ C * h^ρ

def WhiteReturn (γ ρ : ℝ) : Prop :=
  ∃ (S : Type w) (m : MeasurableSpace S) (P : Measure S) (_ : IsProbabilityMeasure P)
    (F : Filtration ℝ≥0 m) (_ : F.IsRightContinuous) (_ : F.IsComplete P)
    (W : WhiteNoise P F) (X : Paths.Process S) (u : Paths.Field S),
    Gaussian.WeakSolution W γ origin X u ∧ ReturnBounds P X (scaling 2 γ) ρ

def JumpReturn (a : Stable.Index) (γ ρ : ℝ) : Prop :=
  ∃ (S : Type w) (m : MeasurableSpace S) (P : Measure S) (_ : IsProbabilityMeasure P)
    (F : Filtration ℝ≥0 m) (_ : F.IsRightContinuous) (_ : F.IsComplete P)
    (N : Stable.MarkedPRM a P F) (X : Paths.Process S) (u : Paths.Field S),
    Stable.LocalWeakSolution N γ origin X u ∧ ReturnBounds P X (scaling a.val γ) ρ

def WhiteBoundary (γ ρ : ℝ) : Prop :=
  ∀ μ : FM, μ ≠ 0 → WhiteSlices.{w} γ μ (OneVersion (1-2*ρ))

def JumpBoundary (a : Stable.Index) (γ ρ : ℝ) : Prop :=
  ∀ μ : FM, μ ≠ 0 → JumpSlices.{w} a γ μ (OneVersion (1-2*ρ))

def WhiteExponent (γ ρ : ℝ) : Prop :=
  0 < ρ ∧ ρ < 1/2 ∧ WhiteReturn.{w} γ ρ ∧ WhiteBoundary.{w} γ ρ

def JumpExponent (a : Stable.Index) (γ ρ : ℝ) : Prop :=
  0 < ρ ∧ ρ < 1/2 ∧ JumpReturn.{w} a γ ρ ∧ JumpBoundary.{w} a γ ρ

def WhiteStart (γ : ℝ) : Prop :=
  ∀ μ : FM, μ ≠ 0 → WhiteExists γ μ ∧ WhiteSlices.{w} γ μ HasDensity

def JumpStart (a : Stable.Index) (γ : ℝ) : Prop :=
  ∀ μ : FM, μ ≠ 0 → JumpExists a γ μ ∧ JumpSlices.{w} a γ μ HasDensity

/-- dimension-proof, with the actual existence and regularity premises. -/
def WhiteDimension (γ : ℝ) : Prop :=
  WhiteStart.{w} γ → ∃ ρ, WhiteExponent.{w} γ ρ

def JumpDimension (a : Stable.Index) (γ : ℝ) : Prop :=
  JumpStart.{w} a γ → ∃ ρ, JumpExponent.{w} a γ ρ

/-- critical-proof, including equality. -/
def WhiteCritical (γ : ℝ) : Prop :=
  ∀ ρ, WhiteExponent.{w} γ ρ → 1 ≤ scaling 2 γ + ρ →
    ∀ μ : FM, μ ≠ 0 → Gaussian.PathwiseUnique.{w} γ μ

def JumpCritical (a : Stable.Index) (γ : ℝ) : Prop :=
  ∀ ρ, JumpExponent.{w} a γ ρ → 1 ≤ scaling a.val γ + ρ →
    ∀ μ : FM, μ ≠ 0 → Stable.SameNoise.{w} a γ μ true

/-- separation-proof, retaining the time-two mass gap on the same driver. -/
def WhiteSeparation (γ : ℝ) : Prop :=
  ∀ ρ, WhiteExponent.{w} γ ρ → scaling 2 γ + ρ < 1 →
    ∀ μ : FM, μ ≠ 0 → Couple.WhiteSeparation.{w} γ μ

def JumpSeparation (a : Stable.Index) (γ : ℝ) : Prop :=
  ∀ ρ, JumpExponent.{w} a γ ρ → scaling a.val γ + ρ < 1 →
    ∀ μ : FM, μ ≠ 0 → Couple.JumpSeparation.{w} a γ μ

end SHEUnified.L40
