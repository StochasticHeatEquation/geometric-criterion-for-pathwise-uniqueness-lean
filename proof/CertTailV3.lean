import CertKernelV2
import Mathlib.Analysis.Normed.Order.Lattice

noncomputable section
open MeasureTheory Real Filter Set Topology
namespace CertAnalytic

def tail (l R m z x : ℝ) :=
  if |x-m| ≤ R then 1-z*(x-m)^2 else (1-z*R^2)*exp (-l*(|x-m|-R))

variable {l R : ℝ}

theorem tail_ac (hl : 0 < l) (R m z a b : ℝ) :
    AbsolutelyContinuousOnInterval (tail l R m z) a b := by
  let u := fun x : ℝ => |x-m|
  let v := fun x : ℝ => max (u x-R) 0
  have hu : LipschitzWith 1 u := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [u, Real.dist_eq, NNReal.coe_one, one_mul]
    simpa only [sub_sub_sub_cancel_right] using abs_abs_sub_abs_le (x-m) (y-m)
  have hc (r : ℝ) : AbsolutelyContinuousOnInterval (fun _ : ℝ => r) a b :=
    (LipschitzWith.const r).lipschitzOnWith.absolutelyContinuousOnInterval
  have U : AbsolutelyContinuousOnInterval u a b :=
    hu.lipschitzOnWith.absolutelyContinuousOnInterval
  have V : AbsolutelyContinuousOnInterval v a b :=
    (lipschitzWith_sup_right (0:ℝ)).comp_absolutelyContinuousOnInterval (U.sub (hc R))
  have W := U.sub V
  have e : tail l R m z = fun x => 1-z*((u x-v x)*(u x-v x)) +
      (1-z*R^2)*(K l 0 (v x)-1) := by
    funext x
    unfold tail v u K
    split_ifs with h
    · rw [max_eq_right (sub_nonpos.mpr h), sub_zero, sub_zero, abs_zero, mul_zero,
        exp_zero, sub_self, mul_zero, add_zero, ← sq, sq_abs]
    · rw [max_eq_left (sub_nonneg.mpr (le_of_not_ge h)), sub_zero,
        abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))]
      ring
  rw [e]
  exact ((hc 1).sub ((W.fun_mul W).const_mul z)).add
    ((((kernel_lip hl 0).comp_absolutelyContinuousOnInterval V).sub (hc 1)).const_mul (1-z*R^2))

theorem glued_sq {f g k : ℝ → ℝ} (m R c : ℝ) (hg : Continuous g)
    (hk : MemLp k 2 volume) (hin : ∀ x, |x-m| < R → f x = g x)
    (hout : ∀ x, R < |x-m| → f x = c*k x) :
    MemLp f 2 volume := by
  let s := Icc (m-R) (m+R)
  have hm : MeasurableSet s := measurableSet_Icc
  have hi : MemLp (s.indicator g) 2 volume := by
    apply (memLp_two_iff_integrable_sq (hg.measurable.indicator hm).aestronglyMeasurable).mpr
    refine (((hg.pow 2).integrableOn_Icc (a := m-R) (b := m+R) (μ := volume)).integrable_indicator hm).congr ?_
    filter_upwards with x
    change s.indicator (fun t => g t ^ 2) x = (s.indicator g x)^2
    by_cases h : x ∈ s <;> simp [h]
  refine (hi.add ((hk.const_mul c).indicator hm.compl.nullMeasurableSet)).ae_eq ?_
  filter_upwards [volume.ae_ne (m-R),volume.ae_ne (m+R)] with x hx hy
  by_cases h : x ∈ s
  · have h1 : |x-m| < R := by
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp h
      rw [abs_lt]
      constructor <;> linarith [lt_of_le_of_ne h₁ (Ne.symm hx),lt_of_le_of_ne h₂ hy]
    simp [h,hin x h1]
  · have h1 : R < |x-m| := by
      by_contra! hh
      rw [abs_le] at hh
      exact h (mem_Icc.mpr ⟨by linarith [hh.1], by linarith [hh.2]⟩)
    simp [h,hout x h1]

theorem tail_HOne (hl : 0 < l) (R m z : ℝ) : HOne (tail l R m z) := by
  let c := (1-z*R^2)*exp (l*R)
  have ho (x : ℝ) (hx : R < |x-m|) : tail l R m z x = c * K l m x := by
    rw [tail,ite_eq_right (not_le.mpr hx)]
    unfold c K
    rw [mul_assoc,← exp_add]
    ring_nf
  have hk := kernel_HOne hl m
  refine ⟨tail_ac hl R m z, glued_sq (g := fun x => 1-z*(x-m)^2) m R c
    (by fun_prop) hk.val (fun x hx => ite_eq_left hx.le) ho,
    glued_sq (g := fun x => -(z*(2*(x-m)))) m R c (by fun_prop) hk.slope ?_ ?_⟩
  · intro x hx
    have e : tail l R m z =ᶠ[𝓝 x] fun y => 1-z*(y-m)^2 := by
      filter_upwards [(continuousAt_id.sub_const m).abs.eventually (gt_mem_nhds hx)] with y hy
      exact ite_eq_left (le_of_lt hy)
    rw [e.deriv_eq]
    convert (((((hasDerivAt_id' x).sub_const m).pow 2).const_mul z).const_sub 1).deriv using 1
    <;> norm_num
    <;> ring
  · intro x hx
    have e : tail l R m z =ᶠ[𝓝 x] fun y => c * K l m y := by
      filter_upwards [(continuousAt_id.sub_const m).abs.eventually (lt_mem_nhds hx)] with y hy
      exact ho y hy
    rw [e.deriv_eq,deriv_const_mul_field]

theorem tail_point (hl : 0 < l) (hr : 0 < R) (m x : ℝ) :
    let z := (R^2+2*R/l)⁻¹
    max 0 (1-z*(x-m)^2) ≤ tail l R m z x ∧ tail l R m z x ≤ 1 := by
  intro z
  have hz : 0 < z := by unfold z; positivity
  have he : 1-z*R^2 = z*(2*R/l) := by
    have hh : z*(R^2+2*R/l) = 1 := inv_mul_cancel₀ (by positivity)
    linarith
  have hc : 0 ≤ 1-z*R^2 := by rw [he]; positivity
  have hd : (1-z*R^2)*l = 2*z*R := by rw [he]; field_simp <;> ring
  unfold tail
  split_ifs with h
  · have h1 := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at h1
    exact ⟨max_le (by nlinarith) le_rfl, sub_le_self _ (by positivity)⟩
  · have h1 := mul_le_mul_of_nonneg_left (add_one_le_exp (-l*(|x-m|-R))) hc
    have h2 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hl.le)
      (sub_nonneg.mpr (le_of_not_ge h)))
    refine ⟨max_le (mul_nonneg hc (exp_pos _).le) ?_,
      (mul_le_of_le_one_right hc h2).trans (sub_le_self _ (by positivity))⟩
    apply le_trans _ h1
    have h3 := mul_nonneg hz.le (sq_nonneg (|x-m|-R))
    have h4 := congrArg (fun a => a*(|x-m|-R)) hd
    nlinarith only [h3,h4,congrArg (fun a => z*a) (sq_abs (x-m))]

theorem parabolic_tail_test (hl : 0 < l) (hr : 0 < R) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (m : ℝ) (hw : Integrable (fun x => (x-m)^2) μ) :
    let z := (R^2+2*R/l)⁻¹
    HOne (tail l R m z) ∧ max 0 (1-z*(∫ x, (x-m)^2 ∂μ)) ≤ ∫ x, tail l R m z x ∂μ := by
  intro z
  have h := tail_HOne hl R m z
  have hm : Measurable (tail l R m z) := by
    unfold tail
    exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const) (by fun_prop) (by fun_prop)
  have hi : Integrable (tail l R m z) μ := by
    refine (integrable_const (μ := μ) (1:ℝ)).mono' hm.aestronglyMeasurable ?_
    filter_upwards with x
    have hx := tail_point hl hr m x
    rw [Real.norm_eq_abs,abs_of_nonneg ((le_max_left _ _).trans hx.1)]
    exact hx.2
  refine ⟨h,max_le (integral_nonneg fun x => (le_max_left _ _).trans (tail_point hl hr m x).1) ?_⟩
  have h1 := integral_mono ((integrable_const (μ := μ) (1:ℝ)).sub (hw.const_mul z)) hi
    (fun x => (le_max_right _ _).trans (tail_point hl hr m x).1)
  simp only [Pi.sub_apply] at h1
  rw [integral_sub (integrable_const (1:ℝ)) (hw.const_mul z),integral_const_mul] at h1
  simpa using h1

#print axioms parabolic_tail_test
end CertAnalytic

