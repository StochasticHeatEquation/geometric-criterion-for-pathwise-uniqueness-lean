import DotRecordedProduct

/-! A predictable time-space process yields a measurable representative
on the real plane by evaluating at the nonnegative part of time.
There is no assumption on the original representative at negative times. -/
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology
noncomputable section
namespace DotIntegrals.Recorded
open SHEClosed.Actual.Limit SheTheorem
variable {Ω E : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {N : ℕ} {X : Ω → E} {u : E → Plane → ℝ}

def onPlane (H : ℝ≥0 → Ω → ℝ → ℝ) (ω : Ω) (z : Plane) :=
  H z.1.toNNReal ω z.2

theorem sample_onPlane (H : ℝ≥0 → Ω → ℝ → ℝ) : sample (onPlane H) = H := by
  funext t ω y
  simp [sample,onPlane]

theorem Source.of_predictable {H : ℝ≥0 → Ω → ℝ → ℝ}
    (hp : PredictableField F H)
    (hr : ∀ᵐ ω ∂P, u (X ω) =ᵐ[Clock.spaceTime N] (fun z => H z.1.toNNReal ω z.2)) :
    Source P F N X u (onPlane H) := by
  refine ⟨?_,by rw [sample_onPlane]; exact hp,hr⟩
  intro ω
  have hm : Measurable (fun z : (ℝ≥0 × Ω) × ℝ => H z.1.1 z.1.2 z.2) :=
    Measurable.mono hp (MeasurableSpace.prod_mono
      (SheTheorem.predictable_le_ambient F) le_rfl) le_rfl
  exact hm.comp (((measurable_real_toNNReal.comp measurable_fst).prodMk
    (show Measurable (fun _ : Plane => ω) from measurable_const)).prodMk measurable_snd)

end DotIntegrals.Recorded
end
