import CertProjectionV3

open MeasureTheory Real Set Filter Topology
noncomputable section
namespace CertAnalytic
set_option maxHeartbeats 1500000
variable {l R : ℝ}

def tailNorm (l R z : ℝ) :=
  (8*z^2*R^3/3+2*l^2*(R-2*z*R^3/3+z^2*R^5/5))/(2*l)+(1-z*R^2)^2

theorem tail_norm (hl : 0 < l) (hr : 0 < R) (m z : ℝ) :
    pair l (tail l R m z) (tail l R m z) = tailNorm l R z := by
  let h := tail l R m z
  let g := fun x => deriv h x * h x + h x * deriv h x
  let F := fun x => deriv h x * deriv h x + l^2*(h x*h x)
  have hh : HOne h := tail_HOne hl R m z
  have hi : Integrable g := (hh.slope.integrable_mul hh.val).add (hh.val.integrable_mul hh.slope)
  have hj : Integrable F := (hh.slope.integrable_mul hh.slope).add
    ((hh.val.integrable_mul hh.val).const_mul (l^2))
  have H := boundary (f := fun x => h x*h x) (hh.val.integrable_mul hh.val) hi
    (fun a b => (hh.ac a b).integral_deriv_mul_eq_sub (hh.ac a b))
  have ext (x : ℝ) (hx : R < |x-m|) : deriv h x =
      ((1-z*R^2)*exp (l*R))*deriv (K l m) x ∧
      h x = ((1-z*R^2)*exp (l*R))*K l m x := by
    have e : h =ᶠ[𝓝 x] fun y => ((1-z*R^2)*exp (l*R))*K l m y := by
      filter_upwards [(continuousAt_id.sub_const m).abs.eventually (lt_mem_nhds hx)] with y hy
      change R < |y-m| at hy
      unfold h
      rw [tail,if_neg (not_le.mpr hy),K,mul_assoc,← exp_add]
      ring_nf
    exact ⟨e.deriv_eq.trans (deriv_const_mul_field _),e.eq_of_nhds⟩
  have hL : h (m-R) = 1-z*R^2 := by
    simp [h,tail,show m-R-m = -R by ring,abs_of_pos hr]
  have hR : h (m+R) = 1-z*R^2 := by simp [h,tail,abs_of_pos hr]
  have L : (∫ x in Iic (m-R), F x) = l*(1-z*R^2)^2 := by
    rw [← hL,pow_two,← (H (m-R)).1,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Iic,
      ae_restrict_of_ae (s := Iic (m-R)) (volume.ae_ne (m-R))] with x hx hn
    have hx' := lt_of_le_of_ne (mem_Iic.mp hx) hn
    obtain ⟨e,d⟩ := ext x (by linarith [neg_le_abs (x-m)])
    unfold F g
    rw [e,d,kernel_left (show x < m by linarith)]
    ring
  have T : (∫ x in Ioi (m+R), F x) = l*(1-z*R^2)^2 := by
    have e : (∫ x in Ioi (m+R), F x) = -l * ∫ x in Ioi (m+R), g x := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx' := mem_Ioi.mp hx
      obtain ⟨e,d⟩ := ext x (by linarith [le_abs_self (x-m)])
      unfold F g
      rw [e,d,kernel_right (show m < x by linarith)]
      ring
    rw [e,(H (m+R)).2,hR]
    ring
  let P := fun x : ℝ => 4*z^2*(x-m)^3/3 +
    l^2*((x-m)-2*z*(x-m)^3/3+z^2*(x-m)^5/5)
  have hab : m-R ≤ m+R := by linarith
  have C : (∫ x in Ioc (m-R) (m+R), F x) = P (m+R)-P (m-R) := by
    rw [← intervalIntegral.integral_of_le hab]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
      (show Continuous P by unfold P; fun_prop).continuousOn ?_ hj.intervalIntegrable
    intro x hx
    have h0 : |x-m| < R := by rw [abs_lt]; constructor <;> linarith [hx.1,hx.2]
    have e : h =ᶠ[𝓝 x] fun y => 1-z*(y-m)^2 := by
      filter_upwards [(continuousAt_id.sub_const m).abs.eventually (gt_mem_nhds h0)] with y hy
      exact if_pos (le_of_lt hy)
    have dx := (hasDerivAt_id' x).sub_const m
    unfold F
    have d1 := (((dx.pow 2).const_mul z).const_sub 1).deriv
    simp only [Pi.pow_apply] at d1
    rw [e.deriv_eq,e.eq_of_nhds,d1]
    convert ((((dx.pow 3).const_mul (4*z^2)).div_const 3).add
      (((dx.sub (((dx.pow 3).const_mul (2*z)).div_const 3)).add
        (((dx.pow 5).const_mul (z^2)).div_const 5)).const_mul (l^2))) using 1 <;> try rfl
    all_goals norm_num [Pi.pow_apply,Pi.add_apply,Pi.sub_apply,Pi.mul_apply] <;> ring
  have E : (∫ x, F x) = (∫ x in Iic (m-R), F x) +
      (∫ x in Ioc (m-R) (m+R), F x) + ∫ x in Ioi (m+R), F x := by
    rw [← setIntegral_union (s := Iic (m-R)) (t := Ioc (m-R) (m+R)) (Set.disjoint_left.mpr fun x hx hy =>
      (not_lt_of_ge (mem_Iic.mp hx)) (mem_Ioc.mp hy).1) measurableSet_Ioc
      hj.integrableOn hj.integrableOn, Iic_union_Ioc_eq_Iic hab]
    simpa using (integral_add_compl (s := Iic (m+R)) measurableSet_Iic hj).symm
  change (∫ x, F x)/(2*l) = _
  rw [E,L,C,T]
  unfold P tailNorm
  field_simp
  <;> ring

theorem parabolic_projection (hl : 0 < l) (hr : 0 < R) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (m : ℝ) (hw : Integrable (fun x => (x-m)^2) μ) :
    let z := (R^2+2*R/l)⁻¹
    (max 0 (1-z*(∫ x, (x-m)^2 ∂μ)))^2 ≤ Unified.Theory02.energy l μ * tailNorm l R z := by
  intro z
  rw [← tail_norm hl hr m z]
  exact tail_projection hl μ hr m hw

#print axioms parabolic_projection
end CertAnalytic

