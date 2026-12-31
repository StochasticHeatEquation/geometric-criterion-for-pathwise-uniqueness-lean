import L14Increment.C35Physical
import L14Increment.C35Observable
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

theorem weight_range {Γ : Type*} (Y : Paths.Process Γ) (x u : Paths.Field Γ)
    (α j : ℝ) (f : Resolve.Probe) (r : ℝ) (t : ℝ≥0) (ω : Γ) :
    weight Y x u α j f r t ω ∈ Icc (0:ℝ) 1 := by
  unfold weight Resolve.tilt
  have h : 0 ≤ Resolve.charge (excessField j u (Group12.Increment.gap x u)) α j f r t ω :=
    integral_nonneg (fun _ => Resolve.price_nonneg _ _ _ _ _ _ _)
  exact ⟨mul_nonneg ((f.flow _).positive _) (Real.exp_pos _).le,
    (mul_le_mul_of_nonneg_right ((f.flow _).bound _) (Real.exp_pos _).le).trans
      (by rw [one_mul]; exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr h))⟩

variable (w : RecoveredPair i γ ν δ P F (Prod.fst ∘ Z))

theorem bounded_eq_weight :
    ∀ᵐ ω ∂P, ∀ (f : Resolve.Probe) (r a b : ℝ), 0 ≤ a →
      bounded i γ f r a b (Z ω) =
      ∫ t in Ioo a b, weight (Local16.gapState w.X w.U)
        (upperField (Prod.fst ∘ Z)) (lowerField (Prod.fst ∘ Z))
        (orderedAlpha i) (orderedAlpha i*γ) f r t.toNNReal ω := by
  filter_upwards [result_eq_weight w] with ω hω
  intro f r a b ha
  apply integral_congr_ae
  have hs : Ioo a b ⊆ Ioi (0:ℝ) := fun _ h => ha.trans_lt h.1
  filter_upwards [ae_mono (Measure.restrict_mono hs le_rfl) hω] with t ht
  rw [ht f r]
  exact clip_id (weight_range _ _ _ _ _ _ _ _ _)

end TimeRead
end SHEUnified.L14Increment
