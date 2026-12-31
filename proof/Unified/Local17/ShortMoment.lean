import Unified.Local17.ProcessInterface
import Unified.Local17.PhysicalAverage

/-! Both centered probes along the short scale interval. The narrow
one has constant backward heat time, even at singular initial states. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped Topology ENNReal NNReal

noncomputable section
namespace Unified.Local17.Physical

universe v

variable {K : Law} {k b s α : ℝ} {μ : FM}

theorem focus_narrow (hs : 0 < s) (ν : FM) (k : ℝ) :
    moment (focus s k 0 ν) 1 = s ^ (-k) * moment ν s := by
  have scale (x : ℝ) : heatKernel 1 ((x-0)/Real.sqrt s) =
      Real.sqrt s * heatKernel s x := by
    rw [sub_zero, heatKernel, ite_eq_left zero_lt_one, heatKernel, ite_eq_left hs,
      div_pow, Real.sq_sqrt hs.le, mul_one, Real.sqrt_mul (by positivity : 0 ≤ 2*Real.pi),
      mul_inv_rev, show -(x^2/s)/(2*1) = -x^2/(2*s) by ring]
    have hp := (Real.sqrt_pos.mpr hs).ne'
    field_simp
  change (∫ z, heatKernel 1 z ∂(ENNReal.ofReal (s ^ (-k-1/2)) •
    (ν : Measure ℝ).map (fun z => (z-0)/Real.sqrt s))) = _
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    integral_map (by fun_prop) (continuous_heatKernel zero_lt_one).aestronglyMeasurable]
  simp_rw [scale, integral_const_mul]
  rw [← mul_assoc, Real.sqrt_eq_rpow, ← Real.rpow_add hs, sub_add_cancel]
  rfl

theorem atStart.narrow (h : atStart.{v} K α μ) (hs : s ∈ Ioc (0:ℝ) 1) (k : ℝ) :
    Integrable (fun ν => moment ν 1) (full K k s μ) ∧
    (∫ ν, moment ν 1 ∂full K k s μ) = s ^ (-k) * moment μ 1 := by
  have mg := moment_meas zero_lt_one
  rw [full,Kernel.map_apply _ (focus_meas _ _ _),
    integrable_map_measure mg.aestronglyMeasurable (focus_meas _ _ _).aemeasurable,
    integral_map (focus_meas _ _ _).aemeasurable mg.aestronglyMeasurable]
  simp only [Function.comp_def, focus_narrow hs.1, integral_const_mul]
  rcases hs.2.eq_or_lt with rfl|lt
  · rw [sub_self,Real.toNNReal_zero,h.zero,integral_dirac' _ _ mg.stronglyMeasurable]
    exact ⟨(integrable_dirac' mg.stronglyMeasurable (by finiteness)).const_mul _,rfl⟩
  obtain ⟨Ω,m,p,F,X,u,prob,path,law,mean⟩ := h
  obtain ⟨i, e⟩ := mean 0 (1-s) s 0 le_rfl (sub_pos.mpr lt) hs.1
  simp only [zero_add, Real.toNNReal_zero, centered, sub_add_cancel] at i e
  have mx : Measurable (X (1-s).toNNReal) := path.adapted.measurable
  have ms := (moment_meas hs.1).aestronglyMeasurable
    (μ := p.map (X (1-s).toNNReal))
  rw [← law,integral_map mx.aemeasurable ms]
  refine ⟨((integrable_map_measure ms mx.aemeasurable).mpr i).const_mul _,congrArg _ ?_⟩
  rw [← integral_condExp (F.le 0), integral_congr_ae e]
  have a : (fun w => moment (X 0 w) 1) =ᵐ[p] fun _ => moment μ 1 :=
    path.initial.mono fun _ h => by simp only [h]
  rw [integral_congr_ae a,integral_const,probReal_univ,one_smul]

theorem wide_time {t : ℝ} (ht : t ∈ Icc (1:ℝ) 128) (μ : FM) :
    moment μ t ≤ Real.sqrt 128 * moment μ 128 := by
  have tp := zero_lt_one.trans_le ht.1
  unfold moment
  rw [← integral_const_mul]
  refine integral_mono (moment_int _ tp)
    ((moment_int _ (by norm_num : (0:ℝ) < 128)).const_mul _) ?_
  intro z
  change heatKernel t z ≤ Real.sqrt 128 * heatKernel 128 z
  rw [heatKernel, ite_eq_left tp, heatKernel, ite_eq_left (by norm_num : (0:ℝ) < 128),
    Real.sqrt_mul (by positivity : 0 ≤ 2*Real.pi) 128, mul_inv_rev, ← mul_assoc,
    ← mul_assoc, mul_inv_cancel₀ (by positivity : Real.sqrt 128 ≠ 0), one_mul]
  refine mul_le_mul (inv_anti₀ (by positivity : 0 < Real.sqrt (2*Real.pi))
    (Real.sqrt_le_sqrt (le_mul_of_one_le_right (by positivity) ht.1)))
    (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
  rw [neg_div,neg_div,neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_left ht.2 (by norm_num))

theorem wide_short (h : heatRead K s μ) (hs : 0 < s) (k : ℝ) :
    Integrable (fun ν => moment ν 128) (full K k s μ) ∧
    (∫ ν, moment ν 128 ∂full K k s μ) = s ^ (-k) * moment μ (1+127*s) := by
  have mg := moment_meas (by norm_num : (0:ℝ)<128)
  rw [full,Kernel.map_apply _ (focus_meas _ _ _),
    integrable_map_measure mg.aestronglyMeasurable (focus_meas _ _ _).aemeasurable,
    integral_map (focus_meas _ _ _).aemeasurable mg.aestronglyMeasurable]
  simp only [Function.comp_def, focus_moment hs, integral_const_mul,h.2.2]
  exact ⟨h.2.1.const_mul _,trivial⟩

end Unified.Local17.Physical
