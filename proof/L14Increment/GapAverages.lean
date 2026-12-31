import L14Increment.TiltRight
import L14Increment.RawMeans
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

set_option synthInstance.maxSize 1200
set_option maxHeartbeats 240000

open Marked Local16 Group12.Increment Tight.Series
namespace Rows

variable [P.IsComplete] (R : Rows i hg ν δ) {φ : ℕ → ℕ} {Z : Ω → Full}
  (hz : Measurable Z) (hφ : StrictMono φ)
  (lim : TendstoInDistribution (fun n => R.rich (φ n)) atTop Z (fun _ => law i) P)
  (w : RecoveredPair i γ ν δ P (usual P (history (source i) hz)) (Prod.fst ∘ Z))

include hφ lim in
theorem weight_right (f : Resolve.Probe) (r : ℝ) :
    ∀ᵐ ω ∂P, IsRightContinuous (fun t =>
      weight (gapState w.X w.U) (upperField (Prod.fst ∘ Z)) (lowerField (Prod.fst ∘ Z))
        (orderedAlpha i) (orderedAlpha i*γ) f r t ω) := by
  obtain ⟨up,lo⟩ := R.rich_both hz lim
  apply Passage.gap_right i hg w.up w.down w.split up.localField lo.localField _ f r
  filter_upwards [R.ordered_limit hφ (lim.continuous_comp continuous_fst)] with ω h
  exact dominated_display (X:=Prod.fst ∘ Prod.snd ∘ Prod.fst ∘ Z)
    (Y:=Prod.fst ∘ Prod.fst ∘ Prod.fst ∘ Z) (ω:=ω) h

include hφ lim in
theorem gap_of_averages (nv : ν ≠ 0)
    (av : ∀ (f : Resolve.Probe) (r : ℝ), Passage.Averaged R φ Z P f r
      (fun d => weight (gapState w.X w.U)
        (upperField (Prod.fst ∘ Z)) (lowerField (Prod.fst ∘ Z))
        (orderedAlpha i) (orderedAlpha i*γ) f r d.toNNReal)) :
    GapEquation (w.pair nv) := by
  refine ⟨_,_,w.up.predictable,w.down.predictable,w.up.leftDensity,w.down.leftDensity,?_⟩
  apply tilt_of_interval_means w.adapted w.up.predictable w.down.predictable
  · intro f r v _
    exact (R.weight_right hz hφ lim w f r).mono fun _ h => h v
  intro f r
  exact Passage.raw_means hz hφ lim
    (weight_meas w.adapted w.up.predictable w.down.predictable _ _ f r)
    (fun t ω => ⟨Resolve.Untilt.tilt_nonneg ..,Resolve.Untilt.tilt_bound ..⟩)
    (R.weight_right hz hφ lim w f r) (av f r)

end Rows

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.Rows.weight_right
#print axioms SHEUnified.L14Increment.Rows.gap_of_averages
