import Unified.TailResidual
import Unified.TailFinite
import Unified.TailTransfer

/-! The actual scalar Walsh coordinates and their exact finite projections.
The energy hypothesis is local to the time window. -/
open MeasureTheory ProbabilityTheory SheTheorem Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Tail
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {E : Type*} [NormedAddCommGroup E] {ι : Type*} [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
    (W : WhiteNoise P F) (b : HilbertBasis ι ℝ E)
    {H : ℝ≥0 → Ω → ℝ → E} {r T : ℝ≥0}
    (h : Pred F H) (hf : ∀ᵐ ω ∂P, clock 2 r T H ω ≠ ∞)

omit m in
theorem clock_two {K : Type*} [NormedAddCommGroup K] (r T : ℝ≥0)
    (J : ℝ≥0 → Ω → ℝ → K) (ω : Ω) : clock 2 r T J ω = windowEnergy r T J ω := by
  simp only [clock,windowEnergy,ENNReal.rpow_two]

omit [IsProbabilityMeasure P] in
include hf in
theorem gaussCoord_local (i : ι) :
    LocallySquareIntegrable P (window r T (component b H i)) := by
  apply scalar_window_local
  filter_upwards [hf] with ω hw
  rw [← clock_two]
  exact ne_top_of_le_ne_top hw (clock_mono (by norm_num) (component_le b i) r T ω)

def gaussCoord (i : ι) (t : ℝ≥0) (ω : Ω) :=
  Real.sqrt 2 * localIntegral W ((component_pred b h i).timeWindow r T)
    (gaussCoord_local b hf i) t ω

theorem gaussCoord_adapted (i : ι) : Adapted F (gaussCoord W b h hf i) := by
  intro t
  exact measurable_const.mul
    (((localIntegral_spec W ((component_pred b h i).timeWindow r T)
      (gaussCoord_local b hf i)).2.2.1 t).measurable)

theorem gaussCoord_continuous (i : ι) (ω : Ω) :
    Continuous (fun t => gaussCoord W b h hf i t ω) :=
  continuous_const.mul ((localIntegral_spec W ((component_pred b h i).timeWindow r T)
    (gaussCoord_local b hf i)).1.1 ω)

theorem gaussCoord_zero (i : ι) :
    ∀ᵐ ω ∂P, ∀ t ≤ r, gaussCoord W b h hf i t ω = 0 := by
  have hx (t : ℝ≥0) : ∀ᵐ ω ∂P, gaussCoord W b h hf i (min t r) ω = 0 := by
    filter_upwards [local_zero_before W ((component_pred b h i).timeWindow r T)
      (gaussCoord_local b hf i) (r:=min t r) (fun s hs ω y => by
        simp [timeWindow,(hs.trans (min_le_right t r)).not_gt])] with ω hw
    exact (congrArg (Real.sqrt 2 * ·) hw).trans (mul_zero _)
  filter_upwards [ae_all_iff.mpr fun n => hx (denseSeq ℝ≥0 n)] with ω hw t ht
  have he := (denseRange_denseSeq ℝ≥0).equalizer
    ((gaussCoord_continuous W b h hf i ω).comp (continuous_id.min (continuous_const (y:=r))))
    (continuous_const (y:=(0:ℝ))) (funext hw)
  simpa [min_eq_left ht] using congrFun he t

omit [IsProbabilityMeasure P] in
include hf in
theorem project_window_finite (u : Finset ι) :
    ∀ᵐ ω ∂P, windowEnergy r T (project b u H) ω ≠ ∞ := by
  filter_upwards [hf] with ω hw
  rw [← clock_two]
  exact ne_top_of_le_ne_top hw (clock_mono (by norm_num) (project_le b u) r T ω)

omit [F.IsRightContinuous] in
include h in
theorem project_coordinates (u : Finset ι) (i : u) :
    PredictableField F (coord (project b u H) i) :=
  component_pred b h i.val

theorem gaussCoord_rectangle (u : Finset ι) :
    rectangle u (gaussCoord W b h hf) =
      Z W (window_pred (project_coordinates b h u) r T)
        (window_local (project_coordinates b h u) (project_window_finite b hf u)) := by
  funext t ω
  ext i
  unfold rectangle Z gaussCoord
  dsimp only
  congr 3
  exact (coord_window r T (project b u H) i).symm

theorem gaussCoord_probability (u : Finset ι) (T' : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    P {ω | ∃ t ≤ T', ε^2 < ∑ i ∈ u, (gaussCoord W b h hf i t ω)^2} ≤
      3 * ∫⁻ ω, min 1 (clock 2 r T (project b u H) ω / ENNReal.ofReal (ε^2)) ∂P := by
  simp_rw [clock_two]
  refine (measure_mono ?_).trans
    (finite_probability W (project_coordinates b h u) (project_window_finite b hf u) T' hε)
  rintro ω ⟨t,ht,hx⟩
  refine ⟨t,ht,?_⟩
  rw [← gaussCoord_rectangle W b h hf u]
  exact lt_of_not_ge (fun he => hx.not_ge
    ((rectangle_sq u _ t ω).symm.le.trans (pow_le_pow_left₀ (norm_nonneg _) he 2)))

theorem gaussCoord_moment (u : Finset ι) {G : Set Ω} (hG : MeasurableSet[F r] G)
    {q : ℝ} (hq : 1 ≤ q) :
    (∫⁻ ω in G, peak (size (rectangle u (gaussCoord W b h hf))) T ω ^ q ∂P) ≤
      ENNReal.ofReal (gaussConst q) * ∫⁻ ω in G, clock 2 r T H ω ^ (q/2) ∂P := by
  rw [gaussCoord_rectangle W b h hf u]
  refine (finite_moment W (project_coordinates b h u) (project_window_finite b hf u)
    hG hq).trans (mul_le_mul_of_nonneg_left (lintegral_mono ?_) zero_le)
  intro ω
  dsimp only
  rw [← clock_two]
  exact ENNReal.rpow_le_rpow (clock_mono (by norm_num) (project_le b u) r T ω)
    (by linarith)

end Unified.Tail
#print axioms Unified.Tail.gaussCoord_adapted
#print axioms Unified.Tail.gaussCoord_continuous
#print axioms Unified.Tail.gaussCoord_zero
#print axioms Unified.Tail.gaussCoord_rectangle
#print axioms Unified.Tail.gaussCoord_probability
#print axioms Unified.Tail.gaussCoord_moment
