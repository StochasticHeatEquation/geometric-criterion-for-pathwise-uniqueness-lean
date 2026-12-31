import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/- The deficit estimate only uses terminal first moments. The probability
space and its filtration can subsequently vary with the sequence index. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ProbabilityTheory Topology
namespace Unified.JointTransport.Rigidity

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {A B : ℝ}

def deficit (P : Measure Ω) (X Y : Ω → ℝ) (A B : ℝ) :=
  Real.sqrt (A*B) - ∫ w, Real.sqrt (X w * Y w) ∂P

private theorem root_cross (hx : Integrable X P) (hy : Integrable Y P)
    (xp : ∀ w, 0 ≤ X w) (yp : ∀ w, 0 ≤ Y w) :
    Integrable (fun w => Real.sqrt (X w * Y w)) P := by
  refine (hx.add hy).mono' ((Real.continuous_sqrt.measurable.comp_aemeasurable
    (hx.aemeasurable.mul hy.aemeasurable)).aestronglyMeasurable) ?_
  refine ae_of_all P fun w => ?_
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sqrt_mul (xp w),Pi.add_apply]
  nlinarith [sq_nonneg (Real.sqrt (X w) - Real.sqrt (Y w)),
    Real.sq_sqrt (xp w),Real.sq_sqrt (yp w),xp w,yp w]

private theorem pointwise (x y c t : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 ≤ c) :
    2*t*|x-c*y| ≤ (Real.sqrt x - Real.sqrt c*Real.sqrt y)^2 +
      (2*t^2)*(x+c*y) := by
  let a := Real.sqrt x
  let b := Real.sqrt c * Real.sqrt y
  have ax : a^2 = x := Real.sq_sqrt hx
  have by' : b^2 = c*y := by
    unfold b
    rw [mul_pow,Real.sq_sqrt hc,Real.sq_sqrt hy]
  change 2*t*|x-c*y| ≤ (a-b)^2 + (2*t^2)*(x+c*y)
  rw [← ax,← by']
  rcases le_total (b^2) (a^2) with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    nlinarith only [sq_nonneg ((a-b)-t*(a+b)),sq_nonneg (t*(a-b))]
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    nlinarith only [sq_nonneg ((a-b)+t*(a+b)),sq_nonneg (t*(a-b))]

theorem terminal_gap (hx : Integrable X P) (hy : Integrable Y P)
    (xp : ∀ w, 0 ≤ X w) (yp : ∀ w, 0 ≤ Y w)
    (ax : ∫ w, X w ∂P = A) (by' : ∫ w, Y w ∂P = B) (ha : 0 < A) (hb : 0 < B) :
    let c := A/B
    let D := deficit P X Y A B
    0 ≤ D ∧
    (∫ w, (Real.sqrt (X w) - Real.sqrt c * Real.sqrt (Y w))^2 ∂P) =
      2 * Real.sqrt c * D ∧
    (∫ w, |X w - c * Y w| ∂P)^2 ≤ 8 * A * Real.sqrt c * D := by
  let c := A/B
  let q := Real.sqrt c
  let D := deficit P X Y A B
  let g := fun w => (Real.sqrt (X w) - q * Real.sqrt (Y w))^2
  let i := ∫ w, |X w - c * Y w| ∂P
  have cp : 0 < c := div_pos ha hb
  have qp : 0 < q := Real.sqrt_pos.mpr cp
  have cb : c*B = A := div_mul_cancel₀ _ hb.ne'
  have qa : q * Real.sqrt (A*B) = A := by
    rw [show q = Real.sqrt c from rfl,← Real.sqrt_mul cp.le,
      show c * (A*B) = A^2 by nlinarith only [congrArg (A * ·) cb],
      Real.sqrt_sq ha.le]
  have ge : g = fun w => (X w + c * Y w) - (2*q) * Real.sqrt (X w * Y w) := by
    funext w
    unfold g
    rw [sub_sq, mul_pow, Real.sq_sqrt (xp w), Real.sq_sqrt (yp w),
      show q^2 = c from Real.sq_sqrt cp.le,Real.sqrt_mul (xp w)]
    ring
  have ih : Integrable (fun w => X w + c * Y w) P := hx.add (hy.const_mul c)
  have jh := (root_cross hx hy xp yp).const_mul (2*q)
  have ig : Integrable g P := by rw [ge]; exact ih.sub jh
  have sh : (∫ w, X w + c * Y w ∂P) = 2 * A := by
    rw [integral_add hx (hy.const_mul c),integral_const_mul,ax,by',cb]
    ring
  have eg : (∫ w, g w ∂P) = 2*q*D := by
    rw [ge,integral_sub ih jh,sh,integral_const_mul]
    unfold D deficit
    rw [mul_sub, mul_assoc 2 q (Real.sqrt (A*B)), qa]
  have nonneg : 0 ≤ D := by
    have h : 0 ≤ ∫ w, g w ∂P := integral_nonneg fun _ => sq_nonneg _
    rw [eg] at h
    exact nonneg_of_mul_nonneg_right h (by positivity)
  refine ⟨nonneg,eg,?_⟩
  have bound (t : ℝ) : 2*t*i ≤ 2*q*D + 2*t^2*(2*A) := by
    have j : Integrable (fun w => |X w - c*Y w|) P := (hx.sub (hy.const_mul c)).abs
    have z : (∫ w, 2*t*|X w-c*Y w| ∂P) ≤
        ∫ w, g w + (2*t^2)*(X w + c*Y w) ∂P :=
      integral_mono (j.const_mul _) (ig.add (ih.const_mul _))
        fun w => pointwise _ _ _ _ (xp w) (yp w) cp.le
    rw [integral_const_mul,integral_add ig (ih.const_mul _),eg,integral_const_mul,sh] at z
    exact z
  have b := bound (i / (4*A))
  field_simp at b
  change i^2 ≤ 8*A*q*D
  nlinarith only [b]

theorem earlier_gap {N : MeasurableSpace Ω} {U V : Ω → ℝ}
    (hx : Integrable X P) (hy : Integrable Y P) (c : ℝ)
    (hu : P[X | N] =ᵐ[P] U) (hv : P[Y | N] =ᵐ[P] V) :
    (∫ w, |U w - c*V w| ∂P) ≤ ∫ w, |X w - c*Y w| ∂P := by
  have h : P[X - c • Y | N] =ᵐ[P] U - c • V := by
    refine (condExp_sub hx (hy.smul c) N).trans ?_
    filter_upwards [hu,hv,condExp_smul (μ:=P) c Y N] with w ha hb hc
    simp only [Pi.sub_apply,hc,Pi.smul_apply,ha,hb]
  calc
    _ = ∫ w, ‖P[X - c • Y | N] w‖ ∂P := by
      apply integral_congr_ae
      filter_upwards [h] with w hw
      rw [hw,Real.norm_eq_abs]
      rfl
    _ ≤ _ := by
      simpa only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Real.norm_eq_abs] using
        (integral_norm_condExp_le (μ:=P) (m:=N) (X - c • Y))

end Unified.JointTransport.Rigidity

#check @Unified.JointTransport.Rigidity.terminal_gap
#print axioms Unified.JointTransport.Rigidity.terminal_gap
#check @Unified.JointTransport.Rigidity.earlier_gap
#print axioms Unified.JointTransport.Rigidity.earlier_gap
