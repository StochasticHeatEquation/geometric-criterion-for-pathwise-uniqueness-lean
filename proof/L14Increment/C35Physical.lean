import L14Increment.C35Left
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Stable
open scoped Topology NNReal ENNReal BoundedContinuousFunction
open SHEClosed.Actual SHEClosed.Actual.Driven SHEClosed.Joint SHEClosed.Conditional
namespace SHEUnified.L14Increment
open Tight Local17.Physical PathSpace L14Amplitude Group12.Increment Marked
set_option synthInstance.maxSize 1200
set_option maxHeartbeats 1200000

namespace TimeRead

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {i : Option Stable.Index} {γ : ℝ} {ν δ : FiniteMeasure ℝ}
    {Z : Ω → Full}

theorem pair_split (U Y : FiniteMeasure ℝ) (g : ℝ →ᵇ ℝ) :
    Gaussian.pair (U+Y) g - Gaussian.pair U g = Gaussian.pair Y g := by
  unfold Gaussian.pair
  rw [FiniteMeasure.toMeasure_add,integral_add_measure
    (g.integrable U.toMeasure) (g.integrable Y.toMeasure),add_sub_cancel_left]

variable (w : RecoveredPair i γ ν δ P F (Prod.fst ∘ Z))

theorem gap_pair :
    ∀ᵐ ω ∂P, ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ∀ (f : Resolve.Probe) (r : ℝ),
      heat (line (Z ω).1.1.1) f r t.toNNReal - heat (line (Z ω).1.2.1) f r t.toNNReal =
      Gaussian.pair (Local16.gapState w.X w.U t.toNNReal ω) (f.flow (r-t.toNNReal)).f := by
  filter_upwards [w.split,right_pair w.up,right_pair w.down] with ω hs hx hu
  filter_upwards [hx,hu] with t hxt hut
  intro f r
  let g := (f.flow (r-t.toNNReal)).f
  have he := pair_split (w.U t.toNNReal ω) (Local16.gapState w.X w.U t.toNNReal ω) g
  rw [← hs _,hxt g,hut g] at he
  exact he

/-- The argument of the limiting exponential is read on the two displays.
On a recovered pair its value agrees with the original physical weight. -/
theorem result_eq_weight :
    ∀ᵐ ω ∂P, ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ∀ (f : Resolve.Probe) (r : ℝ),
      result i γ f r (Z ω) t =
      weight (Local16.gapState w.X w.U)
        (upperField (Prod.fst ∘ Z)) (lowerField (Prod.fst ∘ Z))
        (orderedAlpha i) (orderedAlpha i*γ) f r t.toNNReal ω := by
  filter_upwards [gap_pair w] with ω hω
  filter_upwards [hω] with t ht
  intro f r
  rw [result,ht f r,weight,Resolve.tilt,Resolve.Probe.test,← Real.exp_add,← sub_eq_add_neg]
  rfl

theorem averaged_eq_weight :
    ∀ᵐ ω ∂P, ∀ (f : Resolve.Probe) (r a b : ℝ), 0 ≤ a →
      averaged i γ f r a b (Z ω) =
      ∫ t in Ioo a b, weight (Local16.gapState w.X w.U)
        (upperField (Prod.fst ∘ Z)) (lowerField (Prod.fst ∘ Z))
        (orderedAlpha i) (orderedAlpha i*γ) f r t.toNNReal ω := by
  filter_upwards [result_eq_weight w] with ω hω
  intro f r a b ha
  apply integral_congr_ae
  have hs : Ioo a b ⊆ Ioi (0:ℝ) := fun _ h => ha.trans_lt h.1
  filter_upwards [ae_mono (Measure.restrict_mono hs le_rfl) hω] with t ht
  exact ht f r

variable {hg : 1/orderedAlpha i ≤ γ ∧ γ < 1} {φ : ℕ → ℕ} {R : Rows i hg ν δ}

theorem physical_limit (hφ : StrictMono φ) :
    ∀ᵐ ω ∂P, ∀ (ξ : ℕ → Base i), (∀ n, Good R (φ n) (ξ n)) →
      Tendsto (fun n => R.rich (φ n) (ξ n)) atTop (𝓝 (Z ω)) →
      ∀ (f : Resolve.Probe) (r a b : ℝ), 0 ≤ a →
      Tendsto (fun n => finite R (φ n) f r a b (ξ n)) atTop
        (𝓝 (∫ t in Ioo a b, weight (Local16.gapState w.X w.U)
          (upperField (Prod.fst ∘ Z)) (lowerField (Prod.fst ∘ Z))
          (orderedAlpha i) (orderedAlpha i*γ) f r t.toNNReal ω)) := by
  filter_upwards [averaged_eq_weight w] with ω he
  intro ξ good lim f r a b ha
  rw [← he f r a b ha]
  exact finite_limit hφ good lim f r ha b

end TimeRead
end SHEUnified.L14Increment
