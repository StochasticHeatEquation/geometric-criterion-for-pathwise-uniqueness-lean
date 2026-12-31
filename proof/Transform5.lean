import ShapeParams
open CertSign Real MeasureTheory Set SHEUnified.R1 Filter
open scoped Topology
noncomputable section
namespace Gen.Par
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
variable (P : Gen.Par) {z v : ℝ} {b : ℝ → ℝ}

theorem dSmooth (hb : ContDiff ℝ 1 b) : Continuous (D b) := by
  have hd := hb.continuous_deriv le_rfl
  have hc := hb.continuous
  unfold D
  fun_prop

theorem core_int : IntegrableOn (fun s => |CertSign.K P.p P.d s|) (Ioi 0) := by
  have h := (paper_kernel_moments P.xmem P.beta).1
  rwa [P.kernel] at h

theorem core_cont : ContinuousOn (CertSign.K P.p P.d) (Ioi 0) := by
  rw [← P.kernel]
  apply (Unified.Local19.kernel0_cont P.xmem P.beta).congr
  intro s hs
  exact paper_kernel_eq P.xmem P.beta hs

theorem shift_le (hv : v ∈ Icc (0:ℝ) 1) {s : ℝ} (hs : 0 ≤ s)
    {M : ℝ} (hm : ∀ u ∈ Icc (0:ℝ) 1, |b u| ≤ M) :
    |shift b v s| ≤ M := by
  have he : 1 ≤ den v s := by
    unfold den
    nlinarith [hv.1,one_le_exp_iff.mpr hs]
  have ht : (den v s)⁻¹ ^ 6 ≤ 1 :=
    pow_le_one₀ (inv_nonneg.mpr (den_pos hv s).le) (inv_le_one_of_one_le₀ he)
  unfold shift
  rw [abs_mul,abs_of_nonneg (pow_nonneg (inv_nonneg.mpr (den_pos hv s).le) 6)]
  exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans (hm _ (arg_mem hv s))

theorem compact_bound (hb : ContinuousOn b (Icc (0:ℝ) 1)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc (0:ℝ) 1, |b t| ≤ M := by
  obtain ⟨M,h⟩ := isCompact_Icc.bddAbove_image hb.abs
  exact ⟨max M 0,le_max_right _ _,fun t ht => (h ⟨t,ht,rfl⟩).trans (le_max_left _ _)⟩

theorem shifted_cont (hb : Continuous b) (hv : v ∈ Icc (0:ℝ) 1) :
    Continuous (shift b v) := by
  have ha : Continuous (den v) := by unfold den; fun_prop
  have hat : Continuous (arg v) :=
    (continuous_const.mul continuous_exp).div ha (fun s => (den_pos hv s).ne')
  exact ((ha.inv₀ (fun s => (den_pos hv s).ne')).pow 6).mul (hb.comp hat)

theorem int_shift (hb : Continuous b) (hv : v ∈ Icc (0:ℝ) 1) :
    IntegrableOn (fun s => CertSign.K P.p P.d s*shift b v s) (Ioi 0) := by
  obtain ⟨M,_,hm⟩ := compact_bound hb.continuousOn
  refine (Integrable.mul_const P.core_int M).mono'
    ((P.core_cont.mul (shifted_cont hb hv).continuousOn).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left (shift_le hv (le_of_lt hs) hm) (abs_nonneg _)
#check hasDerivAt_integral_of_dominated_loc_of_deriv_le
#check continuousOn_of_dominated
#check intervalIntegral.integral_of_le
#print axioms int_shift
end Gen.Par
