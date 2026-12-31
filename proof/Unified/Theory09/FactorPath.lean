import Unified.Theory09.SignedPrimitive
import Unified.Theory09.CashCell

open MeasureTheory Filter Set Unified.Stable
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory09
open ProbabilityTheory

def gainCell (B Q : ℝ → ℝ) (s t : ℝ) := B s * (Q t - Q s)

def factorBudget (K : ℝ) := Real.exp K * Real.exp K * (K + 2)

variable {p Q : ℝ → ℝ} {K : ℝ}
structure FactorPath (p Q : ℝ → ℝ) (K : ℝ) : Prop where
  int : ∀ r, IntegrableOn p (Ioc 0 r)
  bound : ∀ r, (∫ s in Ioc 0 r, |p s|) ≤ K
  q : ∀ s, 0 ≤ s → |Q s| ≤ Real.exp K
  rc : ∀ s, 0 ≤ s → Tendsto Q (𝓝[≥] s) (𝓝 (Q s))

theorem factor_le (h : FactorPath p Q K) (s : ℝ) : |multiplier p s| ≤ Real.exp K := by
  rw [multiplier,abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans (clockPrimitive_bound (h.int s) (h.bound s) le_rfl))

theorem factor_int (h : FactorPath p Q K) (r : ℝ) :
    IntegrableOn (fun x => multiplier p x * p x) (Ioc 0 r) := by
  have hm : Measurable (multiplier p) := by
    have he : multiplier p = fun x : ℝ => multiplier p x.toNNReal := by
      funext x
      rcases le_total 0 x with hx|hx
      · rw [Real.coe_toNNReal _ hx]
      · simp [multiplier,clockPrimitive,Real.toNNReal_of_nonpos hx,Ioc_eq_empty_of_le hx]
    rw [he]
    exact (clockPrimitive_cont h.int).rexp.measurable.comp measurable_real_toNNReal
  refine ((h.int r).abs.const_mul (Real.exp K)).mono'
    (hm.aestronglyMeasurable.mul (h.int r).aestronglyMeasurable) ?_
  exact ae_of_all _ fun x => by
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_right (factor_le h x) (abs_nonneg _)

theorem factor_diff (h : FactorPath p Q K) {l r : ℝ} (hl : 0 ≤ l) (hr : l ≤ r) :
    (∫ s in Ioc l r, multiplier p s * p s) = multiplier p r - multiplier p l := by
  have he := signed_primitive (hl.trans hr) (h.int r)
  rw [split_int hl hr (factor_int h r),signed_primitive hl (h.int l)] at he
  linarith

theorem gain_identity (h : FactorPath p Q K) {l r : ℝ} (hl : 0 ≤ l) (hr : l ≤ r) (n : ℕ) :
    cells (gainCell (multiplier p) Q) n l r =
      multiplier p r * Q r - multiplier p l * Q l -
        ∫ s in Ioc l r, Q (rightNode n l r s) * (multiplier p s * p s) := by
  rw [step_int_eq n hr ((factor_int h r).mono_set (Ioc_subset_Ioc_left hl))
    (fun s hs => h.q s (hl.trans hs.1.le))]
  induction n generalizing l r with
  | zero =>
    simp only [cells,gainCell,factor_diff h hl hr]
    ring
  | succ n ih =>
    have ha : l ≤ (l+r)/2 := by linarith
    have hb : (l+r)/2 ≤ r := by linarith
    rw [cells,cells,
      ih hl ha,ih (hl.trans ha) hb]
    ring

theorem gain_majorant (h : FactorPath p Q K) {l r s : ℝ} (hl : 0 ≤ l)
    (hs : s ∈ Ioc l r) (n : ℕ) :
    ‖Q (rightNode n l r s) * (multiplier p s * p s)‖ ≤ Real.exp K * Real.exp K * |p s| := by
  rw [Real.norm_eq_abs,abs_mul,abs_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (h.q _ ((hl.trans hs.1.le).trans
    (rightNode_bounds hs n).1.1)) (factor_le h _) (abs_nonneg _) (Real.exp_pos _).le) (abs_nonneg _)

theorem gain_limit (h : FactorPath p Q K) {l r : ℝ} (hl : 0 ≤ l) (hr : l ≤ r) :
    Tendsto (fun n => cells (gainCell (multiplier p) Q) n l r) atTop
      (𝓝 (multiplier p r * Q r - multiplier p l * Q l -
        ∫ s in Ioc l r, Q s * (multiplier p s * p s))) := by
  simp_rw [gain_identity h hl hr]
  refine tendsto_const_nhds.sub (tendsto_integral_of_dominated_convergence _ ?_
    (((h.int r).mono_set (Ioc_subset_Ioc_left hl)).abs.const_mul
      (Real.exp K * Real.exp K)) ?_ ?_)
  · exact fun n => (step_int n ((factor_int h r).mono_set (Ioc_subset_Ioc_left hl))
      (fun s hs => h.q s (hl.trans hs.1.le))).aestronglyMeasurable
  · exact fun n => (ae_restrict_mem measurableSet_Ioc).mono fun _ hs => gain_majorant h hl hs n
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact ((h.rc _ (hl.trans hs.1.le)).comp (rightNode_tendsto hs)).mul_const _


theorem gain_bound (h : FactorPath p Q K) {l r : ℝ} (hl : 0 ≤ l) (hr : l ≤ r) (n : ℕ) :
    |cells (gainCell (multiplier p) Q) n l r| ≤ factorBudget K := by
  let E := Real.exp K
  have h₁ (s : ℝ) (hs : 0 ≤ s) : |multiplier p s * Q s| ≤ E * E := by
    rw [abs_mul]
    exact mul_le_mul (factor_le h _) (h.q s hs) (abs_nonneg _) (Real.exp_pos _).le
  have hi := ((h.int r).mono_set (Ioc_subset_Ioc_left hl)).abs
  have h₂ : |∫ s in Ioc l r, Q (rightNode n l r s) * (multiplier p s * p s)| ≤ E * E * K := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hi.const_mul (E * E))
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs => gain_majorant h hl hs n) |>.trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left ((setIntegral_mono_set (h.int r).abs
      (ae_of_all _ fun _ => abs_nonneg _) (ae_of_all _ fun _ hx => Ioc_subset_Ioc_left hl hx)).trans
      (h.bound r)) (mul_self_nonneg _)
  rw [gain_identity h hl hr]
  exact (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans
    (add_le_add (h₁ r (hl.trans hr)) (h₁ l hl))) h₂).trans_eq (by unfold factorBudget E; ring))

end Unified.Theory09
