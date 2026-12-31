import L10A2.Physical

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal
namespace Unified.Theory11.BandClosure.A2
open Unified Unified.Theory10 SHEUnified.R2 Unified.Stable Unified.Couple.Lip
set_option maxHeartbeats 600000

variable {O P : Option (ℝ × ℝ)} {D E : Dom} {r L δ : ℝ} {T S : ℝ≥0}
    {b u v f g : Pt → ℝ} {φ : ℝ → ℝ} {M N : Measure Pt} {a : Index}

/-- Integration with respect to the starting point of a positive-lag kernel. -/
theorem previous_row (D : Dom) (hr : 0 ≤ r) (s : ℝ) (p : Pt) :
    Integrable (fun y => k D r (s,y) p) ∧ (∫ y, k D r (s,y) p) ≤ 1 := by
  by_cases h : 0 ≤ s ∧ s < p.1
  · have ha := sub_pos.mpr h.2
    have hi := integrable_heatKernel_sub ha p.2
    have hle (y : ℝ) : k D r (s,y) p ≤ heatKernel (p.1-s) (p.2-y) := by
      simp only [k,ite_eq_left h]
      refine (mul_le_of_le_one_left (row_nn _ _ _) (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) ha.le))).trans
        ((row_le _ _ _).trans_eq ?_)
      dsimp only
      rw [← neg_sub p.2 y,heatKernel_neg]
    have hm : Measurable (fun y => k D r (s,y) p) :=
      (k_meas D r).comp (measurable_prodMk_left.prodMk measurable_const)
    have hi' : Integrable (fun y => k D r (s,y) p) :=
      hi.mono' hm.aestronglyMeasurable (ae_of_all _ fun y => by
        rw [Real.norm_of_nonneg (k_nn _ _ _ _)]; exact hle y)
    exact ⟨hi',(integral_mono hi' hi hle).trans_eq (integral_heatKernel_sub ha p.2)⟩
  simp [k,h]

theorem previous_int (D : Dom) (hr : 0 ≤ r) (T : ℝ≥0) (p : Pt) :
    Integrable (fun q => k D r q p) (strip T) ∧
    (∫ q, k D r q p ∂strip T) ≤ (times T).real univ := by
  have m : Measurable (fun q => k D r q p) :=
    (k_meas D r).comp (measurable_id.prodMk measurable_const)
  have h : Integrable (fun q => k D r q p) (strip T) := by
    refine (integrable_prod_iff m.aestronglyMeasurable).mpr
      ⟨ae_of_all _ (fun s => (previous_row D hr s p).1),?_⟩
    refine (integrable_const (1:ℝ)).mono'
      (m.norm.stronglyMeasurable.integral_prod_right' (ν := volume)).aestronglyMeasurable ?_
    filter_upwards with s
    simp only [Real.norm_of_nonneg (k_nn _ _ _ _),Real.norm_of_nonneg
      (integral_nonneg (fun y => k_nn D r (s,y) p))]
    exact (previous_row D hr s p).2
  refine ⟨h,?_⟩
  rw [integral_prod _ h]
  refine (integral_mono h.integral_prod_left (integrable_const (1:ℝ))
    (fun s => (previous_row D hr s p).2)).trans_eq ?_
  simp [integral_const]

theorem back_prod (D : Dom) (hr : 0 ≤ r) (hm : Measurable f)
    (hi : Integrable f (strip T)) :
    Integrable (fun z : Pt × Pt => k D r z.1 z.2 * f z.2) ((strip T).prod (strip T)) := by
  have m : Measurable (fun z : Pt × Pt => k D r z.1 z.2 * f z.2) :=
    (k_meas D r).mul (hm.comp measurable_snd)
  refine (integrable_prod_iff' m.aestronglyMeasurable).mpr
    ⟨ae_of_all _ (fun p => (previous_int D hr T p).1.mul_const (f p)),?_⟩
  refine (hi.norm.const_mul ((times T).real univ)).mono'
    (m.norm.stronglyMeasurable.integral_prod_left' (μ := strip T)).aestronglyMeasurable ?_
  filter_upwards with p
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  simp only [norm_mul,Real.norm_of_nonneg (k_nn _ _ _ _),integral_mul_const]
  exact mul_le_mul_of_nonneg_right (previous_int D hr T p).2 (norm_nonneg _)

theorem back_integrable (D : Dom) (hr : 0 ≤ r) (hf : BTest f) (hi : Integrable f (strip T)) :
    Integrable (back D r T f) (strip T) :=
  (back_prod D hr hf.1 hi).integral_prod_left

theorem test_mem (hf : BTest f) (hi : Integrable f (strip T)) : MemLp f 2 (strip T) := by
  apply (memLp_two_iff_integrable_sq hf.1.aestronglyMeasurable).mpr
  simpa only [sq] using bmul hi hf

theorem pair_integrable (hu : MemLp u 2 (strip T)) (hf : BTest f)
    (hi : Integrable f (strip T)) : Integrable (fun p => u p * f p) (strip T) :=
  hu.integrable_mul (test_mem hf hi)

theorem weight_mem (r : ℝ) (hb : BTest b) (hu : MemLp u 2 (strip T)) :
    MemLp (weight r b u) 2 (strip T) := by
  obtain ⟨hm,C,hc⟩ := weight_bt r hb
  refine (hu.norm.mul_const C).mono' (hu.aestronglyMeasurable.mul hm.aestronglyMeasurable) ?_
  filter_upwards with p
  rw [weight,norm_mul]
  exact mul_le_mul_of_nonneg_left (hc p) (norm_nonneg _)

theorem square_triangle (D : Dom) (hr : 0 ≤ r) (hm : Measurable u)
    (hu : MemLp u 2 (strip T)) (hf : BTest f) (hi : Integrable f (strip T)) :
    Integrable (fun z : Pt × Pt => u z.1 * k D r z.1 z.2 * f z.2)
      ((strip T).prod (strip T)) := by
  have hx := flow_prod D hr T (hm.pow_const (2:ℕ)) hu.integrable_sq
  have hy := back_prod D hr (hf.1.pow_const (2:ℕ)) (test_mem hf hi).integrable_sq
  have mm : Measurable (fun z : Pt × Pt => u z.1 * k D r z.1 z.2 * f z.2) :=
    ((hm.comp measurable_fst).mul (k_meas D r)).mul (hf.1.comp measurable_snd)
  refine (hx.add hy).mono' mm.aestronglyMeasurable ?_
  filter_upwards with z
  simp only [Pi.add_apply,norm_mul,Real.norm_of_nonneg (k_nn _ _ _ _)]
  have hz : ‖u z.1‖ * ‖f z.2‖ ≤ u z.1 ^ 2 + f z.2 ^ 2 := by
    rw [Real.norm_eq_abs,Real.norm_eq_abs]
    nlinarith [sq_nonneg (|u z.1| - |f z.2|),sq_abs (u z.1),sq_abs (f z.2)]
  convert mul_le_mul_of_nonneg_left hz (k_nn D r z.1 z.2) using 1 <;> ring

theorem flow_dual_two (D : Dom) (hr : 0 ≤ r) (hm : Measurable u)
    (hu : MemLp u 2 (strip T)) (hf : BTest f) (hi : Integrable f (strip T)) :
    Integrable (fun p => flow D r (strip T) u p * f p) (strip T) ∧
    act T (flow D r (strip T) u) f = act T u (back D r T f) := by
  have h := square_triangle D hr hm hu hf hi
  constructor
  · simpa only [flow,integral_mul_const] using h.integral_prod_right
  unfold act flow
  simp_rw [← integral_mul_const]
  rw [← integral_integral_swap (f := fun q p => u q * k D r q p * f p) h]
  simp only [back,mul_assoc,integral_const_mul]

end Unified.Theory11.BandClosure.A2
end
