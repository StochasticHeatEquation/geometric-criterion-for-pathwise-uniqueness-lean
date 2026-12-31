import Unified.Local17.PinActualStrips
import Unified.Local17.DropMartingale

/- Use 0fab9adc Actual/Estimates on the original strong path data.
All input strips are constructed in PinActualStrips. -/
open MeasureTheory Set SheTheorem Unified Unified.Mild G17Closed.Joint
  G17Closed.Conditional G17Closed.Weighted G17Closed.Actual
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local17.Bands

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    {γ q a p : ℝ} {K : ℝ≥0∞}

variable [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {α : Stable.Index} {D : Stable.MarkedPRM α P F}

def whiteBound (γ q : ℝ) :=
  coefficient 2 γ (max 1 (q/2)) q (whiteC q) (whiteC (2*γ*max 1 (q/2)))
def jumpBound (α : Stable.Index) (γ q : ℝ) :=
  coefficient α.val γ 1 q (jumpC α q) (jumpC α (α.val*γ*1))

theorem gaussian_smoothed (h : Gaussian.Solution W γ μ X u) (hq : 1 ≤ q) (T : ℝ≥0) :
    ∃ J, Operator P X T J ∧ SmoothedBound P μ J T (scaling 2 γ) γ q (whiteBound γ q) := by
  obtain ⟨J,op,win⟩ := gaussian_heat h hq T
  have hp : 1 ≤ max 1 (q/2) := le_max_left _ _
  exact ⟨J,op,smoothed_of_strips h.paths op (by norm_num) le_rfl h.admissible.1
    h.admissible.2 hp (zero_lt_one.trans_le hq) (by linarith [le_max_right (1:ℝ) (q/2)])
    (whiteC_ne _) (whiteC_ne _) (gaussian_mass h) (gaussian_strips h hp) win⟩

theorem stable_smoothed (h : Stable.LocalSolution D γ μ X u) (hq : 1 ≤ q)
    (hlt : q < α.val) (T : ℝ≥0) :
    ∃ J, Operator P X T J ∧ SmoothedBound P μ J T (scaling α.val γ) γ q (jumpBound α γ q) := by
  obtain ⟨J,op,win⟩ := stable_heat h hq hlt T
  exact ⟨J,op,smoothed_of_strips h.paths op α.property.1 α.property.2.le h.admissible.1
    h.admissible.2 le_rfl (zero_lt_one.trans_le hq) (by simpa using hlt.le)
    (jumpC_ne _ _) (jumpC_ne _ _) (stable_mass h) (stable_strips h) win⟩

end Unified.Local17.Bands

#check Unified.Local17.Bands.whiteBound
#print axioms Unified.Local17.Bands.whiteBound
#check Unified.Local17.Bands.jumpBound
#print axioms Unified.Local17.Bands.jumpBound
#check Unified.Local17.Bands.gaussian_smoothed
#print axioms Unified.Local17.Bands.gaussian_smoothed
#check Unified.Local17.Bands.stable_smoothed
#print axioms Unified.Local17.Bands.stable_smoothed
