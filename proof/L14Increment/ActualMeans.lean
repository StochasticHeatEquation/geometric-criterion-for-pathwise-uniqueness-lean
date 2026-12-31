import L14Increment.GapAverages
import L14Increment.AllPhysical
import L14Increment.C35ActualBound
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

set_option maxHeartbeats 200000
open Marked Local16 Group12.Increment Tight.Series
namespace Passage


variable {φ : ℕ → ℕ} {Z : Ω → Full} (R : Rows i hg ν δ)

theorem cap_clip (d : ℝ) : cap d = TimeRead.clip d := by
  unfold cap TimeRead.clip
  rcases le_total d 0 with h|h
  · rw [max_eq_left h,min_eq_right zero_le_one,min_eq_right (h.trans zero_le_one),max_eq_left h]
  · rw [max_eq_right h,max_eq_right (le_min zero_le_one h)]

theorem mean_finite (n : ℕ) (f : Resolve.Probe) (r a b : ℝ) (ξ : Base i) :
    mean (bounded R n f r) a b ξ = TimeRead.finite R n f r a b ξ / (b-a) := by
  rw [mean,integral_Ioc_eq_integral_Ioo,TimeRead.finite]
  simp only [bounded,cap_clip]

variable [P.IsComplete] (hz : Measurable Z)
  (w : RecoveredPair i γ ν δ P (usual P (history (source i) hz)) (Prod.fst ∘ Z))

/-- A single full-measure set for all further subsequences. -/
theorem actual_average (hφ : StrictMono φ) (f : Resolve.Probe) (r : ℝ) :
    Averaged R φ Z P f r (fun d => weight (gapState w.X w.U)
      (upperField (Prod.fst ∘ Z)) (lowerField (Prod.fst ∘ Z))
      (orderedAlpha i) (orderedAlpha i*γ) f r d.toNNReal) := by
  intro a b ha hab hbr
  refine ⟨fun n => {ξ | TimeRead.Good R (φ n) ξ},fun n => TimeRead.good_ae R (φ n),?_⟩
  filter_upwards [TimeRead.bounded_eq_weight w] with ω hw
  intro ψ hψ ξ hξ hlim
  have good : ∀ n, TimeRead.Good R ((φ ∘ ψ) n) (ξ n) := hξ
  have h := TimeRead.bounded_limit (hφ.comp hψ) good hlim f r ha.le b
  rw [hw _ _ _ _ ha.le,← integral_Ioc_eq_integral_Ioo] at h
  simp only [mean_finite]
  exact h.div_const _

end Passage

namespace Rows
variable (R : Rows i hg ν δ) [P.IsComplete] {Z : Ω → Full} {φ : ℕ → ℕ}
  (hz : Measurable Z) (hφ : StrictMono φ)
  (lim : TendstoInDistribution (fun n => R.rich (φ n)) atTop Z (fun _ => law i) P)
  (w : RecoveredPair i γ ν δ P (usual P (history (source i) hz)) (Prod.fst ∘ Z))

include hφ lim in
theorem actual_means (f : Resolve.Probe) (r : ℝ) :
    IntervalPast.RawMeans P (history (source i) hz)
      (weight (gapState w.X w.U) (upperField (Prod.fst ∘ Z)) (lowerField (Prod.fst ∘ Z))
        (orderedAlpha i) (orderedAlpha i*γ) f r) r :=
  Passage.raw_means hz hφ lim
    (weight_meas w.adapted w.up.predictable w.down.predictable _ _ f r)
    (fun _ _ => TimeRead.weight_range ..)
    (R.weight_right hz hφ lim w f r) (Passage.actual_average R hz w hφ f r)

include hφ lim in
theorem actual_equation (nv : ν ≠ 0) : GapEquation (w.pair nv) :=
  R.gap_of_averages hz hφ lim w nv (Passage.actual_average R hz w hφ)

end Rows

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.Passage.cap_clip
#print axioms SHEUnified.L14Increment.Passage.mean_finite
#print axioms SHEUnified.L14Increment.Passage.actual_average
#print axioms SHEUnified.L14Increment.Rows.actual_means
#print axioms SHEUnified.L14Increment.Rows.actual_equation
