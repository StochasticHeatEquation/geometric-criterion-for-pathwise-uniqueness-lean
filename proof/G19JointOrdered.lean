import G19RotLocal
import TriHeatDualBridge
import TriEMResidual
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild
open SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open SHEClosed.Actual.Tight SHEClosed.Actual.PathSpace SHEClosed.Actual.Inclusion
open SheTheorem Unified.Stable
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEUnified.Group19.Triangle

open SHEClosed.Actual.Limit Slab SHEUnified.TriHeat Unified.Local16
open Unified.Local17.Physical
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 512
universe w
variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {γ : ℝ} {μ ν : FiniteMeasure ℝ} {u : Paths.Field Ω} {Z : Paths.Process Ω}
    {V : ℕ → Paths.Field Ω} {Q : Measure (Ω × Space)} [IsProbabilityMeasure Q]
    {φ : ℕ → ℕ}

/-- Reconstruct on the original joint history. Both recorded drivers remain
noise in this filtration, so predictable rotation gives the upper solution. -/
theorem white_on_history {W B : WhiteNoise P F} {A' B' : WhiteNoise (prob Q) (history Q F)}
    {h : RootAux.Admissible 2 γ} (l : WhiteLimit W B γ μ Z u V Q φ A' B')
    (q : Approx (.white B) h ν u V) :
    ∃ (Y : Paths.Process (Ω × Space)) (C : WhiteNoise (prob Q) (history Q F)),
      WhiteRotation A' B' C (leftWeight 2 γ (Inclusion.field (old Q) u) (difference Q))
        (rightWeight 2 γ (Inclusion.field (old Q) u) (difference Q)) ∧
      WhiteOutput A' B' C γ μ ν (Inclusion.process (old Q) Z) Y
        (Inclusion.field (old Q) u) (difference Q) := by
  have res := l.rational_residual q (heat_test ν)
  obtain ⟨Y,hz,pg,eq⟩ := white_increment l.obs (admissible h) (B:=B) (W:=B')
    (idx:=address) (δ:=ν) (fun _ => white_record B) l.record₂ res
  exact ⟨Y,white_by_rotation provides_rotation l.pair l.lower hz eq⟩

/-- All marks of each of the two drivers survive the extension. The upper
noise is the actual scaled superposition of these two random measures. -/
theorem marked_on_history {a : Stable.Index} {W B : MarkedPRM a P F}
    {A' B' : MarkedPRM a (prob Q) (history Q F)}
    {h : RootAux.Admissible a.val γ} (l : MarkedLimit W B γ μ Z u V Q φ A' B')
    (q : Approx (.marked B) h ν u V) :
    ∃ (Y : Paths.Process (Ω × Space)) (C : MarkedPRM a (prob Q) (history Q F)),
      C.N = scaledSum A' B' (leftWeight a.val γ (Inclusion.field (old Q) u) (difference Q))
        (rightWeight a.val γ (Inclusion.field (old Q) u) (difference Q)) ∧
      MarkedOutput A' B' C γ μ ν (Inclusion.process (old Q) Z) Y
        (Inclusion.field (old Q) u) (difference Q) := by
  obtain ⟨I,hi⟩ := stageMarks l.obs (admissible h) B
  have res := marked_rationalResidual (l.obs.before 0).pu q φ I hi
  obtain ⟨Y,hz,eq⟩ := marked_increment l.obs (admissible h) (B:=B) (D:=B')
    (idx:=address) (δ:=ν) (fun _ => stable_record B) l.record₂ hi res
  exact ⟨Y,stable_from_increment l.pair l.lower hz eq⟩

end SHEUnified.Group19.Triangle
end

#check @SHEUnified.Group19.Triangle.white_on_history
#print axioms SHEUnified.Group19.Triangle.white_on_history
#check @SHEUnified.Group19.Triangle.marked_on_history
#print axioms SHEUnified.Group19.Triangle.marked_on_history

