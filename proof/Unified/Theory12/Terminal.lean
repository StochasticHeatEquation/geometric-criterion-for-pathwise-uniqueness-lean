import Unified.Theory12.TestNoise
import Unified.Theory12.Conv

noncomputable section
open MeasureTheory Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12

theorem tendsto_sq_norm {E : Type*} [NormedAddCommGroup E] {x : ℕ → E} {y : E}
    (h : Tendsto (fun n => ‖x n - y‖ ^ 2) atTop (𝓝 0)) :
    Tendsto x atTop (𝓝 y) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using h.sqrt

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {a : Stable.Index}

def markTestIntegral (D : Stable.MarkedPRM a P F) {b : ℝ × ℝ → ℝ} {C : ℝ}
    (hb : Measurable b) (hc : ∀ z, ‖b z‖ ≤ C) {f : Ω × Stable.Point → ℝ}
    (h : Stable.MarkedPredictable F f) (hi : MemLp f 2 (P.prod (Stable.intensity a))) :
    Lp ℝ 2 P :=
  D.predictableIntegral (mark_pred hb h)
    (weight_L2 hb hc (q := fun z : Ω × Stable.Point => ((z.2.1 : ℝ),z.2.2.1)) (by fun_prop) hi)

set_option maxHeartbeats 600000 in
theorem mark_terminal (D : Stable.MarkedPRM a P F) (v : ℝ) (g : ℝ →ᵇ ℝ)
    {f : Ω × Stable.Point → ℝ} {u : ℕ → Ω × Stable.Point → ℝ}
    (h : Stable.MarkedPredictable F f) (hi : MemLp f 2 (P.prod (Stable.intensity a)))
    (hu : ∀ n, Stable.MarkedPredictable F (u n))
    (hiu : ∀ n, MemLp (u n) 2 (P.prod (Stable.intensity a)))
    (hl : Tendsto (fun n => ∫ z, (u n z - f z)^2 ∂P.prod (Stable.intensity a)) atTop (𝓝 0)) :
    Tendsto (fun n => markTestIntegral D (grid_meas n v g) (grid_bound n v g) (hu n) (hiu n))
      atTop (𝓝 (markTestIntegral D (line_meas v g) (line_bound v g) h hi)) := by
  apply tendsto_sq_norm
  refine (test_varying v g (q := fun z : Ω × Stable.Point => ((z.2.1 : ℝ),z.2.2.1))
    (by fun_prop) hi hiu hl).congr' (Eventually.of_forall fun n => ?_)
  exact (marked_difference D (mark_pred (grid_meas n v g) (hu n))
    (mark_pred (line_meas v g) h) _ _).symm

omit [IsProbabilityMeasure P] in
theorem white_weight_L2 {b : ℝ × ℝ → ℝ} {C : ℝ}
    (hb : Measurable b) (hc : ∀ z, ‖b z‖ ≤ C) {f : ℝ≥0 → Ω → ℝ → ℝ}
    (hi : MemLp (zeroExtendField f) 2 (volume.prod (P.prod volume))) :
    MemLp (zeroExtendField (whiteWeight b f)) 2 (volume.prod (P.prod volume)) := by
  rw [show zeroExtendField (whiteWeight b f) =
    fun z => b (z.1,z.2.2) * zeroExtendField f z from funext (white_extend b f)]
  exact weight_L2 hb hc (q := fun z => (z.1,z.2.2)) (by fun_prop) hi

def whiteTestIntegral (W : WhiteNoise P F) {b : ℝ × ℝ → ℝ} {C : ℝ}
    (hb : Measurable b) (hc : ∀ z, ‖b z‖ ≤ C) {f : ℝ≥0 → Ω → ℝ → ℝ}
    (h : PredictableField F f) (hi : MemLp (zeroExtendField f) 2 (volume.prod (P.prod volume))) :
    Lp ℝ 2 P :=
  Real.sqrt 2 • predictableIntegral W (white_pred hb h) (white_weight_L2 hb hc hi)

theorem white_terminal (W : WhiteNoise P F) (v : ℝ) (g : ℝ →ᵇ ℝ)
    {f : ℝ≥0 → Ω → ℝ → ℝ} {u : ℕ → ℝ≥0 → Ω → ℝ → ℝ}
    (h : PredictableField F f) (hi : MemLp (zeroExtendField f) 2 (volume.prod (P.prod volume)))
    (hu : ∀ n, PredictableField F (u n))
    (hiu : ∀ n, MemLp (zeroExtendField (u n)) 2 (volume.prod (P.prod volume)))
    (hl : Tendsto (fun n => ∫ z, (zeroExtendField (u n) z - zeroExtendField f z)^2
      ∂volume.prod (P.prod volume)) atTop (𝓝 0)) :
    Tendsto (fun n => whiteTestIntegral W (grid_meas n v g) (grid_bound n v g) (hu n) (hiu n))
      atTop (𝓝 (whiteTestIntegral W (line_meas v g) (line_bound v g) h hi)) := by
  apply tendsto_sq_norm
  simp only [whiteTestIntegral, white_difference, white_extend]
  simpa only [mul_zero] using (test_varying v g (q := fun z => (z.1,z.2.2))
    (by fun_prop) hi hiu hl).const_mul 2

end Unified.Theory12
