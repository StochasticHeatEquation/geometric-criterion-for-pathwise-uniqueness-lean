import Diff7
open CertSign Real MeasureTheory Set SHEUnified.R1 Filter
open scoped Topology ContDiff
noncomputable section
namespace Gen.Par
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
variable (P : Gen.Par) {z v : ℝ} {b : ℝ → ℝ}

open Unified.Theory08
variable (α : Unified.Stable.Index)

theorem auxTop (hz : 0 < z) (hb : ContDiff ℝ ∞ b) (a c e : ℝ) :
    Tendsto (P.aux α b z a c e) atTop (𝓝 0) := by
  obtain ⟨M,hM,hm⟩ := P.sharpBound hb
  obtain ⟨N,hN,hn⟩ := P.sharpBound (Ds hb)
  let L := |e| * (|α.val|+1)*M+(|c+e-a|+|e|)*(|P.d| * N)
  have h : Tendsto (fun x : ℝ => x^(1-α.val)*L) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (sub_pos.mpr α.property.1)).mul_const L
  apply squeeze_zero_norm' _ h
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  have hy : 0 < yy x := by unfold yy;positivity
  have hl : yy x ≤ 1 := by unfold yy;exact div_le_self zero_le_one (by linarith)
  have hs : 0 < z*(1+x) := by positivity
  dsimp only [aux]
  rw [Real.norm_eq_abs,powSplit α hx,mul_assoc _ x,xy hx,abs_mul,abs_of_nonneg
    (mul_nonneg (Real.rpow_nonneg hx.le _) (sub_nonneg.mpr hl))]
  refine mul_le_mul (mul_le_of_le_one_right (by positivity) (by linarith)) ?_ (abs_nonneg _) (by positivity)
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
      (add_le_add le_rfl (by rw [abs_of_pos hy];exact hl))) (abs_nonneg _)) (hm _ hs)
        (abs_nonneg _) (by positivity)
  · rw [abs_mul,abs_mul P.d]
    exact mul_le_mul ((abs_sub _ _).trans (add_le_add le_rfl
      (by rw [abs_mul,abs_of_pos hy];exact mul_le_of_le_one_right (abs_nonneg _) hl)))
      (mul_le_mul_of_nonneg_left (hn _ hs) (abs_nonneg _)) (by positivity) (by positivity)
theorem auxZero (hz : 0 < z) (hb : ContDiff ℝ ∞ b) (a c e : ℝ) :
    ContinuousAt (P.aux α b z a c e) 0 ∧ P.aux α b z a c e 0 = 0 := by
  have hp : 0 < 2-α.val := sub_pos.mpr α.property.2
  have h {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) :
      ContinuousAt (fun x : ℝ => P.sharp u (z*(1+x))) 0 :=
    (P.sharp_diff hu (show 0 < z*(1+0) by positivity)).continuousAt.comp
      (f := fun x : ℝ => z*(1+x)) (by fun_prop)
  have h1 := h hb
  have h2 := h (Ds hb)
  have h3 : ContinuousAt yy 0 := by unfold yy;fun_prop (disch := norm_num)
  have h4 : ContinuousAt (fun x : ℝ => x^(2-α.val)) 0 := continuousAt_id.rpow_const (Or.inr hp.le)
  unfold aux
  exact ⟨by dsimp only;fun_prop,by simp [zero_rpow hp.ne']⟩
#print axioms auxTop
#print axioms auxZero
end Gen.Par
