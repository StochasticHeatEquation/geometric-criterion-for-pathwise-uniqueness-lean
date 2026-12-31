import Unified.LinearInputs16.WienerSineStep
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal RealInnerProductSpace Topology BigOperators
namespace Unified.LinearInputs16
open Unified.Theory10

def gridTime (T : ℝ≥0) (n j : ℕ) : ℝ≥0 := T * (j:ℝ≥0) / (n:ℝ≥0)

theorem grid_zero (T : ℝ≥0) (n : ℕ) : gridTime T n 0 = 0 := by simp [gridTime]
theorem grid_end (T : ℝ≥0) {n : ℕ} (hn : n ≠ 0) : gridTime T n n = T := by
  simp [gridTime,hn]
theorem grid_mono (T : ℝ≥0) (n : ℕ) : Monotone (gridTime T n) := by
  intro i j hij
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hij) zero_le) zero_le

theorem grid_add (T : ℝ≥0) (n j : ℕ) : gridTime T n (j+1) = gridTime T n j + T/(n:ℝ≥0) := by
  simp [gridTime,add_mul,mul_add,add_div]

def sineWeight (k x : ℝ) (s : ℝ≥0) (w : Traj) : ℝ :=
  Real.exp ((s:ℝ)*k^2/2) * Real.sin (k*(x+w s))

theorem sineWeight_bound (k x : ℝ) {s T : ℝ≥0} (hs : s ≤ T) (w : Traj) :
    ‖sineWeight k x s w‖ ≤ Real.exp ((T:ℝ)*k^2/2) := by
  rw [sineWeight,norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le]
  refine (mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one _)).trans ?_
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hs) (sq_nonneg k)) (by positivity))

theorem live_mono (V : Window) {s t : ℝ≥0} (h : s ≤ t) (x : ℝ) :
    V.live ((t:ℝ),x) ⊆ V.live ((s:ℝ),x) := by
  intro w hw
  rw [V.live_iff] at hw ⊢
  simp only [Real.toNNReal_coe] at hw ⊢
  exact fun r hr => hw r (hr.trans h)

theorem sineWeight_meas (k x : ℝ) (s : ℝ≥0) : Measurable (sineWeight k x s) :=
  measurable_const.mul (Real.continuous_sin.measurable.comp
    (measurable_const.mul (measurable_const.add (ContinuousMap.measurable_eval s))))

theorem sineWeight_integrable (k x : ℝ) (s : ℝ≥0) : Integrable (sineWeight k x s) canonicalWiener :=
  (integrable_const (Real.exp ((s:ℝ)*k^2/2))).mono' (sineWeight_meas k x s).aestronglyMeasurable
    (ae_of_all _ (sineWeight_bound k x le_rfl))

theorem sineWeight_live_step (V : Window) (s t : ℝ≥0) (x k : ℝ) :
    (∫ w : Traj in V.live ((s:ℝ),x), sineWeight k x (s+t) w ∂canonicalWiener) =
      ∫ w : Traj in V.live ((s:ℝ),x), sineWeight k x s w ∂canonicalWiener := by
  simp only [sineWeight,integral_const_mul,sine_live_step]
  rw [← mul_assoc,← Real.exp_add]
  congr 2
  push_cast
  ring

def exitTerm (V : Window) (T : ℝ≥0) (n j : ℕ) (x k : ℝ) (w : Traj) : ℝ :=
  (V.live ((gridTime T n j:ℝ≥0),x) \ V.live ((gridTime T n (j+1):ℝ≥0),x)).indicator
    (sineWeight k x (gridTime T n (j+1))) w

def exitSum (V : Window) (T : ℝ≥0) (n : ℕ) (x k : ℝ) (w : Traj) : ℝ :=
  ∑ j ∈ Finset.range n, exitTerm V T n j x k w

theorem exitTerm_integrable (V : Window) (T : ℝ≥0) (n j : ℕ) (x k : ℝ) :
    Integrable (exitTerm V T n j x k) canonicalWiener := by
  exact (sineWeight_integrable k x _).indicator ((V.live_meas _).diff (V.live_meas _))

theorem live_integral_step (V : Window) (T : ℝ≥0) (n j : ℕ) (x k : ℝ) :
    (∫ w : Traj in V.live ((gridTime T n j:ℝ≥0),x), sineWeight k x (gridTime T n j) w ∂canonicalWiener) =
      (∫ w : Traj in V.live ((gridTime T n (j+1):ℝ≥0),x), sineWeight k x (gridTime T n (j+1)) w ∂canonicalWiener) +
        ∫ w, exitTerm V T n j x k w ∂canonicalWiener := by
  have he := sineWeight_live_step V (gridTime T n j) (T/(n:ℝ≥0)) x k
  rw [← grid_add] at he
  rw [← he]
  let A := V.live ((gridTime T n j:ℝ≥0),x)
  let B := V.live ((gridTime T n (j+1):ℝ≥0),x)
  have hBA : B ⊆ A := live_mono V (grid_mono T n (Nat.le_succ j)) x
  have hB := V.live_meas ((gridTime T n (j+1):ℝ≥0),x)
  have hA := V.live_meas ((gridTime T n j:ℝ≥0),x)
  let f := sineWeight k x (gridTime T n (j+1))
  change (∫ w in A, f w ∂canonicalWiener) = (∫ w in B, f w ∂canonicalWiener) + ∫ w, (A\B).indicator f w ∂canonicalWiener
  have hd : Disjoint B (A \ B) := Set.disjoint_sdiff_right
  rw [integral_indicator (hA.diff hB),← setIntegral_union hd (hA.diff hB)]
  · rw [union_diff_cancel hBA]
  · exact (sineWeight_integrable k x _).integrableOn
  · exact (sineWeight_integrable k x _).integrableOn

theorem live_integral_telescopes (V : Window) (T : ℝ≥0) (n j : ℕ) (x k : ℝ) :
    (∫ w : Traj in V.live ((gridTime T n 0:ℝ≥0),x), sineWeight k x (gridTime T n 0) w ∂canonicalWiener) =
      (∫ w : Traj in V.live ((gridTime T n j:ℝ≥0),x), sineWeight k x (gridTime T n j) w ∂canonicalWiener) +
        ∑ i ∈ Finset.range j, ∫ w, exitTerm V T n i x k w ∂canonicalWiener := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [ih,live_integral_step V T n j x k,Finset.sum_range_succ]
      ring

theorem live_integral_grid (V : Window) (T : ℝ≥0) {n : ℕ} (hn : n ≠ 0) (x k : ℝ) :
    (∫ w : Traj in V.live (0,x), sineWeight k x 0 w ∂canonicalWiener) =
      (∫ w : Traj in V.live ((T:ℝ),x), sineWeight k x T w ∂canonicalWiener) +
      ∫ w, exitSum V T n x k w ∂canonicalWiener := by
  have h := live_integral_telescopes V T n n x k
  rw [grid_zero,grid_end T hn] at h
  simp only [exitSum]
  rw [integral_finsetSum _ (fun i _ => exitTerm_integrable V T n i x k)]
  exact h

end Unified.LinearInputs16
#print axioms Unified.LinearInputs16.live_integral_grid
