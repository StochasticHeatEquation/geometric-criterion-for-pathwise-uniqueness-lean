import CertTailV3
import Unified.Theory02.Actual

noncomputable section
open MeasureTheory Real Filter Set Topology
open scoped InnerProductSpace
namespace CertAnalytic
open Unified.Theory02
set_option maxHeartbeats 1000000

variable {l : ℝ} {a b : ℝ → ℝ}

def HOne.vec (ha : HOne a) (l : ℝ) : Lsq :=
  (√(2*l))⁻¹ • (l • ha.val.toLp a - ha.slope.toLp (deriv a))

theorem cancel_ac (ha : HOne a) (hb : HOne b) :
    (∫ x, a x * deriv b x) = -(∫ x, deriv a x * b x) := by
  let g := fun x => deriv a x * b x + a x * deriv b x
  have hi : Integrable g := (ha.slope.integrable_mul hb.val).add (ha.val.integrable_mul hb.slope)
  obtain ⟨A,B⟩ := boundary (f := fun x => a x*b x) (ha.val.integrable_mul hb.val) hi
    (fun x y => (ha.ac x y).integral_deriv_mul_eq_sub (hb.ac x y)) 0
  have h := integral_add_compl (s := Iic (0:ℝ)) measurableSet_Iic hi
  rw [compl_Iic,A,B] at h
  unfold g at h
  have e := integral_add (ha.slope.integrable_mul hb.val) (ha.val.integrable_mul hb.slope)
  simp only [Pi.mul_apply] at e
  rw [e] at h
  linarith

theorem isometry (hl : 0 < l) (ha : HOne a) (hb : HOne b) :
    ⟪ha.vec l,hb.vec l⟫_ℝ = pair l a b := by
  simp only [HOne.vec, real_inner_smul_left, real_inner_smul_right, inner_sub_left,
    inner_sub_right, prod_inner ha.val.coeFn_toLp hb.val.coeFn_toLp,
    prod_inner ha.slope.coeFn_toLp hb.slope.coeFn_toLp,
    prod_inner ha.val.coeFn_toLp hb.slope.coeFn_toLp,
    prod_inner ha.slope.coeFn_toLp hb.val.coeFn_toLp, cancel_ac ha hb]
  unfold pair
  have e := integral_add (ha.slope.integrable_mul hb.slope) ((ha.val.integrable_mul hb.val).const_mul (l^2))
  simp only [Pi.mul_apply] at e
  rw [e,integral_const_mul]
  conv_rhs => arg 2; rw [← Real.sq_sqrt (show 0 ≤ 2*l by positivity)]
  ring

def kernelVec (hl : 0 < l) (t : ℝ) := (kernel_HOne hl t).vec l
def meanVec (hl : 0 < l) (μ : Measure ℝ) := ∫ x, kernelVec hl x ∂μ

theorem kernelVec_eval (hl : 0 < l) (ha : HOne a) (x : ℝ) :
    ⟪ha.vec l,kernelVec hl x⟫_ℝ = a x := by
  rw [kernelVec,isometry hl,reproduce hl x ha]

theorem kernelVec_inner (hl : 0 < l) (x y : ℝ) :
    ⟪kernelVec hl x,kernelVec hl y⟫_ℝ = exp (-l*|x-y|) := by
  rw [show kernelVec hl x = (kernel_HOne hl x).vec l from rfl,
    kernelVec_eval hl (kernel_HOne hl x),K,abs_sub_comm]

theorem mean_identity (hl : 0 < l) (μ : Measure ℝ) [IsFiniteMeasure μ] (ha : HOne a) :
    ⟪ha.vec l,meanVec hl μ⟫_ℝ = ∫ x, a x ∂μ := by
  rw [meanVec,average (kernel_integrable (kernelVec_inner hl))]
  simp only [kernelVec_eval hl ha]

theorem mean_eval (hl : 0 < l) (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    ⟪kernelVec hl t,meanVec hl μ⟫_ℝ = ∫ x, exp (-l*|t-x|) ∂μ := by
  rw [meanVec,average (kernel_integrable (kernelVec_inner hl))]
  simp only [kernelVec_inner]

theorem mean_sq (hl : 0 < l) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ‖meanVec hl μ‖^2 = energy l μ :=
  average_norm (kernel_integrable (kernelVec_inner hl)) (kernelVec_inner hl)

theorem kernel_estimates (hl : 0 < l) (μ : Measure ℝ) [IsFiniteMeasure μ] (ha : HOne a) :
    2*(∫ x, a x ∂μ) ≤ energy l μ + pair l a a ∧
    (∫ x, a x ∂μ)^2 ≤ energy l μ * pair l a a := by
  rw [← mean_identity hl μ ha,← mean_sq hl μ,← isometry hl ha ha,real_inner_self_eq_norm_sq]
  constructor
  · have h := sq_nonneg ‖ha.vec l - meanVec hl μ‖
    rw [norm_sub_sq_real] at h
    linarith
  · have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (ha.vec l) (meanVec hl μ)) 2
    rw [sq_abs,mul_pow,mul_comm] at h
    exact h

theorem both_estimates (hl : 0 < l) (μ : Measure ℝ) [IsFiniteMeasure μ] (ha : HOne a)
    {n : ℝ → ℝ} (hn : MemLp n 2 volume) (hn0 : ∀ᵐ x ∂volume, 0 ≤ n x)
    (hμ : μ = volume.withDensity (fun x => ENNReal.ofReal (n x))) :
    2*(∫ x, a x ∂μ) ≤ min ((∫ x, n x^2) + ∫ x, a x^2) (energy l μ + pair l a a) := by
  refine le_min ?_ (kernel_estimates hl μ ha).1
  rw [hμ,integral_withDensity_eq_integral_toReal_smul₀
    hn.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),← integral_const_mul,
    ← integral_add (memLp_two_iff_integrable_sq hn.aestronglyMeasurable |>.mp hn)
      (memLp_two_iff_integrable_sq ha.val.aestronglyMeasurable |>.mp ha.val)]
  have he : (fun x => (ENNReal.ofReal (n x)).toReal • a x) =ᵐ[volume] fun x => n x*a x := by
    filter_upwards [hn0] with x hx
    rw [ENNReal.toReal_ofReal hx,smul_eq_mul]
  apply integral_mono_ae (((hn.integrable_mul ha.val).congr he.symm).const_mul 2)
    (((memLp_two_iff_integrable_sq hn.aestronglyMeasurable).mp hn).add
      ((memLp_two_iff_integrable_sq ha.val.aestronglyMeasurable).mp ha.val))
  filter_upwards [hn0] with x hx
  simp only [Pi.add_apply,ENNReal.toReal_ofReal hx,smul_eq_mul]
  nlinarith [sq_nonneg (n x-a x)]

theorem tail_projection (hl : 0 < l) (μ : Measure ℝ) [IsProbabilityMeasure μ] {R : ℝ}
    (hr : 0 < R) (m : ℝ) (hw : Integrable (fun x => (x-m)^2) μ) :
    let z := (R^2+2*R/l)⁻¹
    let h := tail l R m z
    (max 0 (1-z*(∫ x, (x-m)^2 ∂μ)))^2 ≤ energy l μ * pair l h h := by
  obtain ⟨hh,he⟩ := parabolic_tail_test hl hr μ m hw
  exact (pow_le_pow_left₀ (le_max_left _ _) he 2).trans (kernel_estimates hl μ hh).2

#print axioms mean_identity
#print axioms mean_eval
#print axioms mean_sq
#print axioms both_estimates
#print axioms tail_projection
end CertAnalytic

