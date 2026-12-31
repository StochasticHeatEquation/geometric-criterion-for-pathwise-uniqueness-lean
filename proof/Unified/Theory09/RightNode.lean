import Unified.Theory09.ProductLimit

open MeasureTheory Filter Set Unified.Stable
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory09
open ProbabilityTheory

def rightNode : ℕ → ℝ → ℝ → ℝ → ℝ
  | 0, _, r, _ => r
  | n+1, l, r, s =>
    if s ≤ (l+r)/2 then rightNode n l ((l+r)/2) s else rightNode n ((l+r)/2) r s

theorem rightNode_bounds {s l r : ℝ} (hs : s ∈ Ioc l r) (n : ℕ) :
    rightNode n l r s ∈ Icc s r ∧ rightNode n l r s - s ≤ (r-l)*(1/2:ℝ)^n := by
  induction n generalizing l r with
  | zero =>
    simp only [rightNode,pow_zero,mul_one]
    exact ⟨⟨hs.2,le_rfl⟩,sub_le_sub_left hs.1.le _⟩
  | succ n ih =>
    rw [rightNode,pow_succ]
    split
    next h =>
      obtain ⟨ha,hb⟩ := ih (show s ∈ Ioc l ((l+r)/2) from ⟨hs.1,h⟩)
      exact ⟨⟨ha.1,ha.2.trans (by linarith [hs.1,hs.2])⟩,hb.trans_eq (by ring)⟩
    next h =>
      obtain ⟨ha,hb⟩ := ih (show s ∈ Ioc ((l+r)/2) r from ⟨lt_of_not_ge h,hs.2⟩)
      exact ⟨ha,hb.trans_eq (by ring)⟩

theorem rightNode_tendsto {s l r : ℝ} (hs : s ∈ Ioc l r) :
    Tendsto (fun n => rightNode n l r s) atTop (𝓝[≥] s) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,.of_forall fun n => (rightNode_bounds hs n).1.1⟩
  rw [tendsto_iff_dist_tendsto_zero]
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul (r-l)
  rw [mul_zero] at h
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) h
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (rightNode_bounds hs n).1.1)]
  exact (rightNode_bounds hs n).2

theorem rightStep_meas (Q : ℝ → ℝ) (n : ℕ) (l r : ℝ) :
    Measurable (fun s => Q (rightNode n l r s)) := by
  induction n generalizing l r with
  | zero => simp only [rightNode]; exact measurable_const
  | succ n ih =>
    simp only [rightNode,apply_ite Q]
    exact Measurable.ite (measurableSet_le measurable_id measurable_const) (ih _ _) (ih _ _)

theorem split_int {b : ℝ → ℝ} {l m r : ℝ} (hl : l ≤ m) (hr : m ≤ r)
    (hi : IntegrableOn b (Ioc l r)) :
    (∫ x in Ioc l r, b x) = (∫ x in Ioc l m, b x) + ∫ x in Ioc m r, b x := by
  rw [← Ioc_union_Ioc_eq_Ioc hl hr, setIntegral_union (s := Ioc l m) (t := Ioc m r)
    (disjoint_left.mpr fun _ hx hy => hy.1.not_ge hx.2) measurableSet_Ioc
    (hi.mono_set (Ioc_subset_Ioc_right hr)) (hi.mono_set (Ioc_subset_Ioc_left hl))]

theorem step_int {b Q : ℝ → ℝ} {l r K : ℝ} (n : ℕ)
    (hi : IntegrableOn b (Ioc l r)) (hq : ∀ s ∈ Ioc l r, |Q s| ≤ K) :
    IntegrableOn (fun s => Q (rightNode n l r s) * b s) (Ioc l r) := by
  refine (hi.abs.const_mul K).mono'
    ((rightStep_meas Q n l r).aestronglyMeasurable.mul hi.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [Real.norm_eq_abs,abs_mul]
  have h := (rightNode_bounds hs n).1
  exact mul_le_mul_of_nonneg_right (hq _ ⟨hs.1.trans_le h.1,h.2⟩) (abs_nonneg _)

theorem step_int_eq {b Q : ℝ → ℝ} {l r K : ℝ} (n : ℕ)
    (hl : l ≤ r) (hi : IntegrableOn b (Ioc l r)) (hq : ∀ s ∈ Ioc l r, |Q s| ≤ K) :
    (∫ s in Ioc l r, Q (rightNode n l r s) * b s) =
      cells (fun a c => Q c * ∫ s in Ioc a c, b s) n l r := by
  induction n generalizing l r with
  | zero => simp only [rightNode,cells,integral_const_mul]
  | succ n ih =>
    let m := (l+r)/2
    have h₁ : l ≤ m := by unfold m; linarith
    have h₂ : m ≤ r := by unfold m; linarith
    rw [split_int h₁ h₂ (step_int _ hi hq),cells,
      ← ih h₁ (hi.mono_set (Ioc_subset_Ioc_right h₂))
        (fun s hs => hq _ (Ioc_subset_Ioc_right h₂ hs)),
      ← ih h₂ (hi.mono_set (Ioc_subset_Ioc_left h₁))
        (fun s hs => hq _ (Ioc_subset_Ioc_left h₁ hs))]
    congr 1
    · apply setIntegral_congr_fun measurableSet_Ioc
      intro s hs
      simp only [rightNode,show s ≤ (l+r)/2 from hs.2,↓reduceIte,m]
    · apply setIntegral_congr_fun measurableSet_Ioc
      intro s hs
      simp only [rightNode,show ¬ s ≤ (l+r)/2 from hs.1.not_ge,↓reduceIte,m]

end Unified.Theory09
