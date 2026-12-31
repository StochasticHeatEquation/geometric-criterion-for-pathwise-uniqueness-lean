import L14Increment.OrderLimit
import L14Increment.GaussianSolution
import Unified.Local16.GapMeasure
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Stable
open scoped Topology NNReal ENNReal
namespace SHEUnified.L14Increment
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Stable.Index}
open SHEClosed.Actual SHEClosed.Actual.Driven
variable {k : ℕ} {γ α s M : ℝ} {T : ℝ≥0}
  {μ ν : FiniteMeasure ℝ}

open Unified.Mild
open scoped BoundedContinuousFunction
variable {N : ℕ} {t : ℝ≥0} {r : ℝ} {g : Test} {x u : Paths.Field Ω} {p : Control F}

open Tight Local17.Physical PathSpace
variable {i : Option Stable.Index} {δ : FiniteMeasure ℝ}
    {hg : 1/orderedAlpha i ≤ γ ∧ γ < 1}

open SHEClosed.Joint SHEClosed.Conditional Tight.Series
variable {φ : ℕ → ℕ} {Z : Ω → Records}

def HasDriver (i : Option Stable.Index) (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 m) [F.IsComplete P] [F.IsRightContinuous] (Y : Ω → Tight.State) : Prop :=
  match i with
  | none => ∃ W : WhiteNoise P F, ∀ᵐ ω ∂P, (Y ω).2 = Limit.white W ω
  | some a => ∃ D : MarkedPRM a P F, ∀ᵐ ω ∂P, (Y ω).2 = Limit.stable D ω

theorem prog (hφ : StrictMono φ) : Tendsto (fun n => φ n+2) atTop atTop :=
  tendsto_atTop_mono (fun _ => Nat.le_add_right _ 2) hφ.tendsto_atTop

variable [F.IsComplete P] [F.IsRightContinuous]

theorem recover_one {Y : Ω → Tight.State} (i : Option Stable.Index)
    (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1)
    (μ : FiniteMeasure ℝ) (B : ℕ → MarkedPRM (source i) (law i) (past i))
    (hφ : StrictMono φ)
    (lim : TendstoInDistribution (fun n => stageRecord i hg μ B (φ n))
      atTop Y (fun _ => law i) P)
    (recorded : RawRealization P F Y) (driver : HasDriver i P F Y) :
    ∃ X, orderedWeak i γ P F μ X ∧
      Paths.WeakData P F (orderedAlpha i) μ X (display (Prod.fst ∘ Y)) := by
  have hp : ∀ n, 0 < φ n + 2 := fun _ => by omega
  cases i with
  | none =>
    obtain ⟨W,he⟩ := driver
    obtain ⟨X,hx⟩ := white_layer_solution (Ωn:=fun _ => Base none) (Pn:=fun _ => law none)
      (Fn:=fun _ => past none) W (fun n => B (φ n)) μ (fun n => (row none (φ n)).layer)
      (fun _ => Band.white_scale_bound auxiliaryIndex (by omega))
      hp (prog hφ) hg.1 hg.2 recorded.predictable recorded.localField
      (lim.congr (fun _ => EventuallyEq.rfl) (by
        rw [recorded.exactPath]
        exact he.mono fun _ e => Prod.ext rfl e))
    exact ⟨X,⟨W,_,hx⟩,hx.paths⟩
  | some a =>
    obtain ⟨D,he⟩ := driver
    obtain ⟨X,hx⟩ := stable_solution (Ωn:=fun _ => Base (some a)) (Pn:=fun _ => law (some a))
      (Fn:=fun _ => past (some a)) D (fun n => B (φ n)) μ hp (prog hφ) hg.1 hg.2
      recorded.predictable recorded.localField
      (lim.congr (fun _ => EventuallyEq.rfl) (by
        rw [recorded.exactPath]
        exact he.mono fun _ e => Prod.ext rfl e))
    exact ⟨X,⟨D,_,hx⟩,hx.paths⟩

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.recover_one
