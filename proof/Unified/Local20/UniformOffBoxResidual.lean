import Unified.Local20.UniformOffBoxCore

/-! The actual truncated secant residual in rawClock meets the general
bounded measurable residual theorem without assuming its error decay. -/
open Filter Set MeasureTheory ProbabilityTheory Unified SheTheorem CriticalGeometry
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local18

def secantResidual (γ b x y : ℝ) : ℝ :=
  x^γ-y^γ-truncatedSlope γ b x y*(x-y)

theorem secantResidual_bound {γ b x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hb : 0 < b) (hg : 0 < γ) (hg' : γ < 1) :
    |secantResidual γ b x y| ≤ (b^(-1/(1-γ)))^γ ∧
    |secantResidual γ b x y| ≤ |x-y|^γ ∧
    ((b^(-1/(1-γ)) < x ∨ b^(-1/(1-γ)) < y) → secantResidual γ b x y = 0) := by
  let H := b^(-1/(1-γ))
  have pH : 0 ≤ H := Real.rpow_nonneg hb.le _
  have e := (truncatedResidual hx hy hb hg hg').2.2
  change |secantResidual γ b x y| ≤
      (if 0 < max x y ∧ max x y ≤ H then |x-y|^γ else 0) at e
  by_cases hcap : 0 < max x y ∧ max x y ≤ H
  · rw [if_pos hcap] at e
    have hxy : |x-y| ≤ max x y := by rw [abs_le]; constructor <;> linarith [le_max_left x y,le_max_right x y]
    exact ⟨e.trans (Real.rpow_le_rpow (abs_nonneg _) (hxy.trans hcap.2) hg.le),e,
      fun h => False.elim (h.elim (fun hx => (not_lt_of_ge ((le_max_left x y).trans hcap.2)) hx)
        (fun hy => (not_lt_of_ge ((le_max_right x y).trans hcap.2)) hy))⟩
  · rw [if_neg hcap] at e
    have z : secantResidual γ b x y = 0 := abs_eq_zero.mp (e.antisymm (abs_nonneg _))
    exact ⟨e.trans (Real.rpow_nonneg pH _),e.trans (Real.rpow_nonneg (abs_nonneg _) _),fun _ => z⟩

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {u v : Paths.Field Ω} {γ b k h s x α : ℝ}

def secantWindow (u v : Paths.Field Ω) (γ b k h s x : ℝ) (w : Ω) (z : ℝ × ℝ) :=
  secantResidual γ b (zoomHeight u h k s x w z) (zoomHeight v h k s x w z)

theorem secantWindow_residual (pu : Paths.PredictableField F.predictable u)
    (pv : Paths.PredictableField F.predictable v) (hh : 0 < h)
    (hb : 0 < b) (hg : 0 < γ) (hg' : γ < 1) :
    GeneralWindowResidual P (zoomHeight u h k s x) (zoomHeight v h k s x)
      (secantWindow u v γ b k h s x) γ (b^(-1/(1-γ))) ((b^(-1/(1-γ)))^γ) := by
  have mf := zoomHeightMeasurable pu h k s x
  have mg := zoomHeightMeasurable pv h k s x
  have d := (mf.pow_const γ).sub (mg.pow_const γ)
  have z := (measurable_const (a := b)).min (d.div (mf.sub mg))
  refine ⟨d.sub (z.mul (mf.sub mg)),?_⟩
  exact ae_of_all _ fun p =>
    secantResidual_bound (by unfold zoomHeight height; positivity)
      (by unfold zoomHeight height; positivity) hb hg hg'

theorem secantWindow_clock :
    slabIntegral (generalIntensity α (secantWindow u v γ b k h s x)) =
      rawClock u v α γ b k h s x := rfl

end Unified.Local18
#print axioms Unified.Local18.secantWindow_residual
#print axioms Unified.Local18.secantWindow_clock
