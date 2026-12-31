import L14Increment.RecoverPair
import L14Increment.Paper
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Stable
open scoped Topology NNReal ENNReal
namespace SHEUnified.L14Increment
variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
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

open Local16 Group12.Increment
variable {φ : ℕ → ℕ} {Z : Ω → Records}

def RecoveredPair.pair [F.IsComplete P] [F.IsRightContinuous]
    (w : RecoveredPair i γ ν δ P F Z) (nv : ν ≠ 0) : OrderedWeakPair.{0} i γ ν δ where
  Ω := Ω
  P := P
  F := F
  X := w.X
  U := w.U
  Z := gapState w.X w.U
  upper := w.upper
  lower := Or.inl ⟨nv,w.lower⟩
  adapted := w.adapted
  split := w.split

theorem RecoveredPair.input [F.IsComplete P] [F.IsRightContinuous]
    (w : RecoveredPair i γ ν δ P F Z) (nv : ν ≠ 0) {R : Rows i hg ν δ}
    (h : Compatible R P F (gapState w.X w.U) (upperField Z) (lowerField Z)) :
    LimitInput i hg ν δ :=
  ⟨R,w.pair nv,upperField Z,lowerField Z,w.up.predictable,w.down.predictable,
    w.up.leftDensity,w.down.leftDensity,h⟩

theorem Rows.realize [P.IsComplete] (R : Rows i hg ν δ)
    (hz : Measurable Z) (hφ : StrictMono φ)
    (lim : TendstoInDistribution (fun n => R.record (φ n)) atTop Z (fun _ => law i) P)
    (dx : HasDriver i P (usual P (Records.history hz)) (Prod.fst ∘ Z))
    (du : HasDriver i P (usual P (Records.history hz)) (Prod.snd ∘ Z)) :
    Nonempty (RecoveredPair i γ ν δ P (usual P (Records.history hz)) Z) := by
  obtain ⟨top,low⟩ := R.both hz lim
  exact R.recover hφ lim top low dx du

theorem Extract.realize {R : Rows i hg ν δ} {Q : ProbabilityMeasure Records}
    (e : Extract R Q φ)
    (dx : HasDriver i (completion Q) (allPast Q) (Prod.fst ∘ project Q))
    (du : HasDriver i (completion Q) (allPast Q) (Prod.snd ∘ project Q)) :
    Nonempty (RecoveredPair i γ ν δ (completion Q) (allPast Q) (project Q)) :=
  R.realize (project_meas Q) e.1 e.2.1 dx du

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.RecoveredPair.input
#print axioms SHEUnified.L14Increment.Rows.realize
#print axioms SHEUnified.L14Increment.Extract.realize
