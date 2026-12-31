import Second6
open CertSign Real MeasureTheory Set SHEUnified.R1 Filter
open scoped Topology ContDiff
noncomputable section
namespace Gen.Par
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
variable (P : Gen.Par) {z v : ℝ} {b : ℝ → ℝ}

open Unified.Theory08
variable {h : ℝ} {ρ : ℝ → ℝ}
theorem cap_le {r : ℝ} (hh : 0 < h) (hr : h/2 < r) : P.cap r ≤ P.cap (h/2) := by
  have hk : 0 ≤ P.k+1/2 := by linarith [P.k0,Real.sqrt_nonneg (3/2)]
  have hf : 0 ≤ φ := by unfold φ;positivity
  unfold cap
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (by positivity) hr.le
    (neg_nonpos.mpr hk)) hf
theorem timeBase (hh : 0 < h) [IsFiniteMeasure (ac ρ)] (x : ℝ)
    (B : ℝ → ℝ) (hm : Measurable B) (hb : ∀ t, |B t| ≤ 1) (a c : ℝ)
    (hd : ∀ y r, 0 < r → HasDerivAt (fun v => P.weight v x y*B (P.coordT v x y))
      ((a*(P.weight r x y*B (P.coordT r x y))+
      c*(P.weight r x y*(P.coordT r x y^2*B (P.coordT r x y))))/r) r) :
    HasDerivAt (fun r => P.rawM ρ x r B)
      ((a*P.rawM ρ x h B+c*P.rawM ρ x h (fun t => t^2*B t))/h) h := by
  have hw : ∀ r, Measurable (P.weight r x) := fun r => P.aw r x
  have ht : ∀ r, Measurable (P.coordT r x) := fun r => P.tw r x
  have e {r} (hr : 0 < r) (y : ℝ) :
      |P.weight r x y*B (P.coordT r x y)| ≤ P.cap r := by
    rw [abs_mul,abs_of_pos (P.wp hr x y)]
    exact (mul_le_of_le_one_right (P.wp hr x y).le (hb _)).trans (P.bounded_weight hr x y)
  have f {r} (hr : 0 < r) (y : ℝ) :
      |P.weight r x y*(P.coordT r x y^2*B (P.coordT r x y))| ≤ P.cap r*(2*P.c) := by
    rw [← mul_assoc,abs_mul,abs_of_nonneg (mul_nonneg (P.wp hr x y).le (sq_nonneg _))]
    exact (mul_le_of_le_one_right (mul_nonneg (P.wp hr x y).le (sq_nonneg _)) (hb _)).trans
      (P.weighted_sq hr x y)
  have i : Integrable (fun y => P.weight h x y*B (P.coordT h x y)) (ac ρ) :=
    (integrable_const (P.cap h)).mono' (by fun_prop) (Eventually.of_forall
      (fun y => by rw [Real.norm_eq_abs];exact e hh y))
  have j : Integrable (fun y => P.weight h x y*(P.coordT h x y^2*B (P.coordT h x y))) (ac ρ) :=
    (integrable_const (P.cap h*(2*P.c))).mono' (by fun_prop) (Eventually.of_forall
      (fun y => by rw [Real.norm_eq_abs];exact f hh y))
  unfold rawM
  rw [← integral_const_mul,← integral_const_mul c,← integral_add (i.const_mul a) (j.const_mul c),
    ← integral_div]
  apply under (ac ρ) (Ioi_mem_nhds (show h/2 < h by linarith))
    (fun r y => P.weight r x y*B (P.coordT r x y))
    (fun r y => (a*(P.weight r x y*B (P.coordT r x y))+
      c*(P.weight r x y*(P.coordT r x y^2*B (P.coordT r x y))))/r)
    (by intro r;fun_prop) (by fun_prop) (P.cap h)
    ((|a| * P.cap (h/2)+|c| * (P.cap (h/2)*(2*P.c)))/(h/2)) (e hh)
  · intro y r h'
    have hr := mem_Ioi.mp h'
    have hp : 0 < r := by linarith
    have hc := P.cp
    rw [abs_div,abs_of_pos hp]
    refine (div_le_div_of_nonneg_left (abs_nonneg _) (show 0 < h/2 by positivity) hr.le).trans (div_le_div_of_nonneg_right ?_ (by positivity))
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul a,abs_mul c]
    exact add_le_add (mul_le_mul_of_nonneg_left ((e hp y).trans (P.cap_le hh hr)) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left ((f hp y).trans (mul_le_mul_of_nonneg_right (P.cap_le hh hr)
        (by positivity))) (abs_nonneg _))
  exact fun y r hr => hd y r ((show 0 < h/2 by positivity).trans hr)
#print axioms timeBase
end Gen.Par
