import L14Increment.Pareto

/-! Cross error for one *compensated* Laplace test, integrated against
the actual joint mark law. The bound is uniform in the lower amplitude. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open scoped Topology NNReal ENNReal
namespace SHEUnified.L14Increment
variable {d p q A B α γ σ : ℝ}

def psi (x : ℝ) := Real.exp (-x) - 1 + x

def defect (α d σ A B q : ℝ) :=
  psi (σ * upper α d A B q) - psi (σ * lower α B q) -
    psi (σ * (upper α d A B q - lower α B q))

theorem psi_sub (x y : ℝ) :
    psi (x+y) - psi x - psi y = (1-Real.exp (-x))*(1-Real.exp (-y)) := by
  unfold psi
  rw [neg_add,Real.exp_add]
  ring

theorem psi_bound {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ psi (x+y) - psi x - psi y ∧ psi (x+y) - psi x - psi y ≤ x*y := by
  have aux (t : ℝ) (ht : 0 ≤ t) : 0 ≤ 1-Real.exp (-t) ∧ 1-Real.exp (-t) ≤ t :=
    ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)),by linarith [Real.add_one_le_exp (-t)]⟩
  rw [psi_sub]
  exact ⟨mul_nonneg (aux x hx).1 (aux y hy).1,mul_le_mul (aux x hx).2 (aux y hy).2
    (aux y hy).1 hx⟩

theorem defect_bound (ha : 0 < α) (hd : 0 ≤ d) (hs : 0 ≤ σ)
    (hb : 0 ≤ B) (l : B ≤ A) (hq : q ∈ Ioc d 1) :
    0 ≤ defect α d σ A B q ∧ defect α d σ A B q ≤ σ^2 * A * upper α d A B q := by
  have hp := psi_bound (mul_nonneg hs (split_jump ha hd hb l hq).1)
    (mul_nonneg hs (sub_nonneg.mpr (jump_order ha hd hb l hq)))
  rw [← mul_add,add_sub_cancel] at hp
  refine ⟨hp.1,hp.2.trans ?_⟩
  convert mul_le_mul_of_nonneg_left (cross_bound ha hd hb l hq) (sq_nonneg σ) using 1 <;> ring

theorem tail_integrable (hd : 0 < d) (α : ℝ) : Integrable (tail α) (quantiles d) := by
  have c : ContinuousOn (tail α) (Icc d 1) :=
    continuousOn_id.rpow_const (fun x hx => Or.inl (hd.trans_le hx.1).ne')
  exact (c.integrableOn_Icc).mono_set Ioc_subset_Icc_self

def factor (α : ℝ) := 1 / (-α⁻¹ + 1)

theorem tail_int (ha : 1 < α) (hd : 0 < d) (h1 : d ≤ 1) :
    (∫ q, tail α q ∂quantiles d) ≤ factor α := by
  have hi : α⁻¹ < 1 := inv_lt_one_of_one_lt₀ ha
  unfold quantiles tail
  rw [← intervalIntegral.integral_of_le h1,
    integral_rpow (Or.inl (by linarith : -1 < -α⁻¹)), Real.one_rpow,factor]
  exact div_le_div_of_nonneg_right (sub_le_self _ (Real.rpow_nonneg hd.le _)) (by linarith)

theorem upper_int (ha : 1 < α) (hd : 0 < d) (h1 : d ≤ 1) (hA : 0 ≤ A) (B : ℝ) :
    Integrable (upper α d A B) (quantiles d) ∧
      (∫ q, upper α d A B q ∂quantiles d) ≤ A * factor α := by
  let f := rearrange d (share α A B)
  have h : MeasurePreserving f (quantiles d) (quantiles d) := preserve hd.le _
  have m : Measurable (tail α) := by unfold tail; fun_prop
  refine ⟨(h.integrable_comp_of_integrable (tail_integrable hd α)).const_mul A,?_⟩
  change (∫ q, A * tail α (f q) ∂quantiles d) ≤ _
  rw [integral_const_mul,← integral_map h.measurable.aemeasurable m.aestronglyMeasurable,h.map_eq]
  exact mul_le_mul_of_nonneg_left (tail_int ha hd h1) hA

theorem defect_int (ha : 1 < α) (hd : 0 < d) (h1 : d ≤ 1)
    (hs : 0 ≤ σ) (hb : 0 ≤ B) (l : B ≤ A) :
    Integrable (defect α d σ A B) (quantiles d) ∧
    (∫ q, defect α d σ A B q ∂quantiles d) ∈ Icc 0 (σ^2 * A^2 * factor α) := by
  have hu := upper_int ha hd h1 (hb.trans l) B
  have hi := hu.1.const_mul (σ^2 * A)
  have hm : Measurable (defect α d σ A B) := by
    have m : Measurable (upper α d A B) :=
      upper_meas measurable_const measurable_const measurable_id _ _
    unfold defect psi lower tail
    fun_prop
  have h : ∀ᵐ q ∂quantiles d, 0 ≤ defect α d σ A B q ∧
      defect α d σ A B q ≤ σ^2 * A * upper α d A B q :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ hq =>
      defect_bound (zero_lt_one.trans ha) hd.le hs hb l hq
  have hj := hi.mono_nonneg hm.aestronglyMeasurable (h.mono fun _ e => e.1)
    (h.mono fun _ e => e.2)
  refine ⟨hj,integral_nonneg_of_ae (h.mono fun _ e => e.1),
    (integral_mono_ae hj hi (h.mono fun _ e => e.2)).trans ?_⟩
  rw [integral_const_mul]
  convert mul_le_mul_of_nonneg_left hu.2 (mul_nonneg (sq_nonneg σ) (hb.trans l)) using 1
  ring

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.psi_bound
#print axioms SHEUnified.L14Increment.defect_bound
#print axioms SHEUnified.L14Increment.tail_int
#print axioms SHEUnified.L14Increment.upper_int
#print axioms SHEUnified.L14Increment.defect_int
