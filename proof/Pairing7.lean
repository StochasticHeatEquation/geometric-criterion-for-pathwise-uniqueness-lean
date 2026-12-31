import Both7
open CertSign Real MeasureTheory Set SHEUnified.R1 Filter
open scoped Topology ContDiff
noncomputable section
namespace Gen.Par
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
variable (P : Gen.Par) {z v : ℝ} {b : ℝ → ℝ}

open Unified.Theory08
variable {h : ℝ} {ρ : ℝ → ℝ}
local notation "κ" => Unified.Theory08.K
def smoothLap (h x : ℝ) (p : ℝ × ℝ) :=
  let t := P.coordT h x p.1
  let s := P.coordT h x p.2
  P.weight h x p.1 * P.weight h x p.2 *
    (((t^2+s^2)/P.c-2)*κ t s + 2*width t s + 2*P.c*(119/100)^2*κ t s)/h
def pairLap (ρ : ℝ → ℝ) (x h : ℝ) :=
  (∫ p, P.smoothLap h x p ∂(ac ρ).prod (ac ρ)) -
    (4*P.c*(119/100)/h)*P.q1 ρ x h ^ 2 * (∫ t, P.dens h x (P.q1 ρ x h) ρ t ^ 2)
theorem pairedLap (hh : 0 < h) [IsFiniteMeasure (ac ρ)] (x : ℝ) (hz : 0 < P.q1 ρ x h) :
    P.pairLap ρ x h = P.lap3 ρ x h := by
  let μ := (ac ρ).prod (ac ρ)
  have hK (t s : ℝ) : |κ t s| ≤ 1 := by rw [← Real.norm_eq_abs];exact K_bound t s
  have i : Integrable (P.prodK x h κ) μ :=
    (integrable_const (P.cap h^2)).mono' (P.prod_meas x h (k := κ)
      (by unfold Function.uncurry Unified.Theory08.K;fun_prop)).aestronglyMeasurable (Eventually.of_forall
      (fun p => by rw [Real.norm_eq_abs];exact P.prod_bound hh x p hK))
  have j : Integrable (P.prodK x h pairM) μ :=
    (integrable_const (P.cap h^2*(4*P.c))).mono' (P.prod_meas x h (k := pairM)
      (by unfold Function.uncurry pairM Unified.Theory08.K;fun_prop)).aestronglyMeasurable (Eventually.of_forall
      (fun p => by rw [Real.norm_eq_abs];exact P.prod_m_bound hh x p))
  have k : Integrable (P.prodK x h width) μ :=
    (integrable_const (P.cap h^2)).mono' (P.prod_meas x h (k := width)
      (by unfold Function.uncurry width Unified.Theory08.K;fun_prop)).aestronglyMeasurable (Eventually.of_forall
      (fun p => by rw [Real.norm_eq_abs];exact P.prod_bound hh x p width_le))
  let u := 2*P.c*(119/100)^2
  have e : P.smoothLap h x = (fun p => (((fun p => P.prodK x h pairM p/P.c) - (fun p => 2*P.prodK x h κ p) +
      (fun p => 2*P.prodK x h width p) + (fun p => u*P.prodK x h κ p)) p)/h) := by
    funext p
    simp only [smoothLap,prodK,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,Pi.div_apply,smul_eq_mul,u,pairM]
    ring
  rw [pairLap,e,integral_div,integral_add' (((j.div_const P.c).sub (i.const_mul 2)).add
    (k.const_mul 2)) (i.const_mul u),integral_add' ((j.div_const P.c).sub (i.const_mul 2))
    (k.const_mul 2),integral_sub' (j.div_const P.c) (i.const_mul 2),integral_div,
    integral_const_mul,integral_const_mul,integral_const_mul,P.prod_eq x h pairM j,
    P.prod_eq x h κ i,P.prod_eq x h width k,lap3,q3,diagM,P.diag hh hz]
  unfold u
  ring
#print axioms pairedLap
end Gen.Par
