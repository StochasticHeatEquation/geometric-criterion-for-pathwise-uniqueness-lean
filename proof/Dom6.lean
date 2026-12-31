import Edge6
open CertSign Real MeasureTheory Set SHEUnified.R1 Filter
open scoped Topology ContDiff
noncomputable section
namespace Gen.Par
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
variable (P : Gen.Par) {z v : ℝ} {b : ℝ → ℝ}

open Unified.Theory08
variable {h : ℝ}
def cap (h : ℝ) := h^(-(P.k+1/2))*φ
theorem cap_p (hh : 0 < h) : 0 < P.cap h := by unfold cap φ;positivity
theorem weighted_sq (hh : 0 < h) (x y : ℝ) :
    P.weight h x y * P.coordT h x y ^ 2 ≤ P.cap h * (2*P.c) := by
  have hc := P.cp
  have hv := P.cap_p hh
  let v := (x-y)^2/(2*h)
  have he : exp (-v)*v ≤ 1 := by
    rw [Real.exp_neg,inv_mul_le_iff₀ (exp_pos _)]
    linarith [Real.add_one_le_exp v]
  have e : P.coordT h x y ^ 2 = v*(2*P.c) := by rw [P.coord_sq hh];unfold v;ring
  rw [e]
  change P.cap h * exp (-(x-y)^2/(2*h)) * _ ≤ _
  rw [neg_div,← mul_assoc,mul_assoc (P.cap h)]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hv.le he) (by positivity)
theorem weighted_abs (hh : 0 < h) (x y : ℝ) :
    P.weight h x y * |P.coordT h x y| ≤ P.cap h * (1+2*P.c) := by
  have g := P.wp hh x y
  have w : P.weight h x y ≤ P.cap h := P.bounded_weight hh x y
  have e : |P.coordT h x y| ≤ 1+P.coordT h x y^2 := by
    nlinarith [sq_nonneg (|P.coordT h x y|-1),sq_abs (P.coordT h x y)]
  exact (mul_le_mul_of_nonneg_left e g.le).trans (by linarith [P.weighted_sq hh x y])
theorem under {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
    {s : Set ℝ} (hs : s ∈ 𝓝 h) (F H : ℝ → Y → ℝ)
    (fm : ∀ r, Measurable (F r)) (hm : Measurable (H h))
    (a b : ℝ) (fa : ∀ y, |F h y| ≤ a) (hb : ∀ y, ∀ r ∈ s, |H r y| ≤ b)
    (hd : ∀ y, ∀ r ∈ s, HasDerivAt (fun v => F v y) (H r y) r) :
    HasDerivAt (fun v => ∫ y, F v y ∂μ) (∫ y, H h y ∂μ) h := by
  have hi : Integrable (F h) μ := (integrable_const a).mono' (fm h).aestronglyMeasurable
    (Eventually.of_forall (fun y => by rw [Real.norm_eq_abs];exact fa y))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
    (Eventually.of_forall (fun r => (fm r).aestronglyMeasurable)) hi hm.aestronglyMeasurable
    (Eventually.of_forall (fun y r hr => by rw [Real.norm_eq_abs];exact hb y r hr))
    (integrable_const b) (Eventually.of_forall hd)).2
#print axioms under
#print axioms weighted_abs
end Gen.Par
