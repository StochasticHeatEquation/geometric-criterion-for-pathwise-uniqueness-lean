import L14Increment.UsualAverages
import L14Increment.LimitRead

/-! D at the frozen V9 reading. Only the raw event identities and right
limits still have to be supplied by the limit argument. -/

noncomputable section
open MeasureTheory Filter Set Unified Unified.Mild
open scoped NNReal ENNReal Topology
namespace SHEUnified.L14Increment
open SHEClosed.Actual.Tight Local17.Physical Group12.Increment L14Amplitude

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [P.IsComplete] {G : Filtration ℝ≥0 m} {Z : Paths.Process Ω} {x u : Paths.Field Ω}
    {a j r : ℝ} {f : Resolve.Probe} {s t : ℝ≥0} {A : Set Ω}

omit m in
/-- In the original tilt the unit bound is pointwise and unconditional. -/
theorem weight_norm_le_one (Z : Paths.Process Ω) (x u : Paths.Field Ω)
    (a j : ℝ) (f : Resolve.Probe) (r : ℝ) (t : ℝ≥0) (ω : Ω) :
    ‖weight Z x u a j f r t ω‖ ≤ 1 := by
  unfold weight
  rw [Real.norm_of_nonneg (Resolve.Untilt.tilt_nonneg ..)]
  exact Resolve.Untilt.tilt_bound ..

/-- The equality is oriented as in Resolve.TiltEquation. We use the very same
Z, x, u and original filtration throughout. -/
theorem weight_event_of_means (hz : Adapted (usual P G) Z)
    (hx : Paths.PredictableField (usual P G).predictable x)
    (hu : Paths.PredictableField (usual P G).predictable u)
    (hrc : ∀ v : ℝ≥0, (v : ℝ) < r → ∀ᵐ ω ∂P,
      ContinuousWithinAt (fun z => weight Z x u a j f r z ω) (Ioi v) v)
    (h : IntervalPast.RawMeans P G (weight Z x u a j f r) r)
    (hst : s ≤ t) (htr : (t : ℝ) < r) (hA : MeasurableSet[usual P G s] A) :
    ∫ ω in A, weight Z x u a j f r t ω ∂P =
      ∫ ω in A, weight Z x u a j f r s ω ∂P := by
  symm
  exact IntervalPast.recover
    (fun v _ => (weight_meas hz hx hu a j f r v).aestronglyMeasurable)
    (fun v _ => ae_of_all _ (weight_norm_le_one Z x u a j f r v))
    hrc h hst htr (fun v hv _ => IntervalPast.usual_rep hA v hv)

/-- Direct interface with the original quantified equation. This is a
conditional implication. It does not construct a joint limit. -/
theorem tilt_of_interval_means (hz : Adapted (usual P G) Z)
    (hx : Paths.PredictableField (usual P G).predictable x)
    (hu : Paths.PredictableField (usual P G).predictable u)
    (hrc : ∀ (f : Resolve.Probe) (r : ℝ) (v : ℝ≥0), (v : ℝ) < r → ∀ᵐ ω ∂P,
      ContinuousWithinAt (fun z => weight Z x u a j f r z ω) (Ioi v) v)
    (h : ∀ (f : Resolve.Probe) (r : ℝ), IntervalPast.RawMeans P G (weight Z x u a j f r) r) :
    Resolve.TiltEquation P (usual P G) Z
      (excessField j u (Group12.Increment.gap x u)) a j := by
  intro f r s t st tr A hA
  exact weight_event_of_means hz hx hu (hrc f r) (h f r) st tr hA

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.weight_norm_le_one
#print axioms SHEUnified.L14Increment.weight_event_of_means
#print axioms SHEUnified.L14Increment.tilt_of_interval_means
