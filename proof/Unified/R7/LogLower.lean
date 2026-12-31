import Mathlib
noncomputable section
namespace L29Moment
open Real Set
set_option maxHeartbeats 3500000
def d (x v : ℝ) := 1-v+v*x
def A (x v : ℝ) := -log (d x v)/(1-x)
def B (y v : ℝ) := (1/d y v+log (d y v)-1)/(1-y)^2

theorem pos_d {x v : ℝ} (hx : 0 < x) (hv : v ∈ Icc (0:ℝ) 1) : 0 < d x v := by
  unfold d
  rcases hv.1.eq_or_lt with h|h
  · rw [← h]; norm_num
  exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hv.2) (mul_pos h hx)

theorem deriv_d (x v : ℝ) : HasDerivAt (d x) (0-1+1*x) v :=
  ((hasDerivAt_const v (1:ℝ)).sub (hasDerivAt_id' v)).add ((hasDerivAt_id' v).mul_const x)

theorem deriv_A {x v : ℝ} (hx : 0 < x) (hx' : x < 1) (hv : v ∈ Icc (0:ℝ) 1) :
    HasDerivAt (A x) (1/d x v) v := by
  have hd := (pos_d hx hv).ne'
  have he := (sub_pos.mpr hx').ne'
  convert (((deriv_d x v).log hd).neg.div_const (1-x)) using 1
  <;> first | rfl | (field_simp; ring)

theorem deriv_B {y v : ℝ} (hy : 0 < y) (hy' : y < 1) (hv : v ∈ Icc (0:ℝ) 1) :
    HasDerivAt (B y) (v/(d y v)^2) v := by
  have hd := (pos_d hy hv).ne'
  have he := (sub_pos.mpr hy').ne'
  have h := deriv_d y v
  convert ((((hasDerivAt_const v (1:ℝ)).div h hd).add (h.log hd)).sub_const 1).div_const
    ((1-y)^2) using 1
  <;> first | rfl | (field_simp; unfold d; ring)

def slope (y : ℝ) := (1-y+y*log y)/(y*(1-y)^2)
def base (y : ℝ) := -log y/(1-y)

theorem log_lower {x y : ℝ} (hx : 0 < x) (hx' : x ≤ 1) (hy : 0 < y) (hy' : y < 1) :
    (base y+slope y*y)*(1-x)-slope y*(x*(1-x)) ≤ -log x := by
  rcases hx'.eq_or_lt with rfl|hx'
  · simp
  let F := fun v => A x v - A y v - (y-x)*B y v
  have hd (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) :
      HasDerivAt F (((x-y)*v)^2/(d x v*(d y v)^2)) v := by
    have ha := (pos_d hx hv).ne'
    have hb := (pos_d hy hv).ne'
    convert ((deriv_A hx hx' hv).sub (deriv_A hy hy' hv)).sub
      ((deriv_B hy hy' hv).const_mul (y-x)) using 1
    <;> first | rfl | (field_simp; unfold d; ring)
  have hm : MonotoneOn F (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun v hv => (hd v hv).continuousAt.continuousWithinAt)
      (fun v hv => (hd v (interior_subset hv)).differentiableAt.differentiableWithinAt) ?_
    intro v hv
    rw [(hd v (interior_subset hv)).deriv]
    exact div_nonneg (sq_nonneg _) (mul_nonneg (pos_d hx (interior_subset hv)).le (sq_nonneg _))
  have h0 : F 0 = 0 := by simp [F,A,B,d]
  have h1 : B y 1 = slope y := by
    simp only [B,d,sub_self,zero_add,one_mul,slope]
    have he := (sub_pos.mpr hy').ne'
    field_simp
    ring
  have hh := hm (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  rw [h0] at hh
  unfold F at hh
  rw [h1] at hh
  simp only [A,d,sub_self,zero_add,one_mul] at hh
  have hb : base y + (y-x)*slope y ≤ -log x/(1-x) := by unfold base; linarith
  linarith only [(le_div_iff₀ (sub_pos.mpr hx')).mp hb]

#print axioms log_lower
end L29Moment
