import Laplacian7
open CertSign Real MeasureTheory Set SHEUnified.R1 Filter
open scoped Topology ContDiff
noncomputable section
namespace Gen.Par
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
variable (P : Gen.Par) {z v : ℝ} {b : ℝ → ℝ}

open Unified.Theory08
variable {h : ℝ}
def Q (h x y w : ℝ) := P.weight h x y * P.weight h x w *
  Unified.Theory08.K (P.coordT h x y) (P.coordT h x w)
def cutQ (h x w r y : ℝ) := P.gaussY h x 1 y * P.weight h x w * exp (r*(y-w))
theorem cutD (h x w r y : ℝ) :
    HasDerivAt (P.cutQ h x w r) (P.cutQ h x w r y*((x-y)/h+r)) y := by
  have d := ((P.gy1 h x 1 y).mul_const (P.weight h x w)).mul
    (((hasDerivAt_id' y).sub_const w).const_mul r).exp
  convert d using 1
  · rfl
  unfold cutQ
  ring
theorem cutDD (h x w r y : ℝ) :
    deriv (deriv (P.cutQ h x w r)) y = P.cutQ h x w r y*(((x-y)/h+r)^2-1/h) := by
  have e : deriv (P.cutQ h x w r) = fun y => P.cutQ h x w r y*((x-y)/h+r) :=
    funext fun y => (P.cutD h x w r y).deriv
  have d := (P.cutD h x w r y).mul ((((hasDerivAt_id' y).const_sub x).div_const h).add_const r)
  rw [e,show deriv (fun y => P.cutQ h x w r y*((x-y)/h+r)) y = _ from d.deriv]
  ring
theorem orderQ (hh : 0 < h) (x : ℝ) {y w : ℝ} (hy : y < w) :
    (fun t => P.Q h x t w) =ᶠ[𝓝 y] P.cutQ h x w (119/100*√(P.c/h)) ∧
    P.Q h x y =ᶠ[𝓝 w] P.cutQ h x y (-(119/100*√(P.c/h))) := by
  have hc := P.cp
  have e (u v : ℝ) (hu : u < v) : P.Q h x u v =
      P.weight h x u * P.weight h x v * exp (119/100*√(P.c/h)*(u-v)) := by
    rw [Q,Unified.Theory08.K,coordT,coordT,← mul_sub,sub_sub_sub_cancel_right,
      abs_of_neg (mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hu))]
    congr 2
    ring
  have g (u : ℝ) : P.gaussY h x 1 u = P.weight h x u := by simp [gaussY,cap,weight]
  constructor
  · filter_upwards [Iio_mem_nhds hy] with t ht
    rw [e t w ht,cutQ,g]
  filter_upwards [Ioi_mem_nhds hy] with t ht
  rw [e y t ht,cutQ,g,mul_comm (P.weight h x y)]
  congr 2
  ring
theorem lap_lt (hh : 0 < h) (x : ℝ) {y w : ℝ} (hy : y < w) :
    deriv (deriv (fun u => P.Q h x u w)) y + deriv (deriv (P.Q h x y)) w =
      P.smoothLap h x (y,w) := by
  obtain ⟨e,f⟩ := P.orderQ hh x hy
  rw [e.deriv.deriv_eq,f.deriv.deriv_eq,P.cutDD,P.cutDD,← e.eq_of_nhds,← f.eq_of_nhds]
  have hc := P.cp
  have ha : |P.coordT h x y-P.coordT h x w| = √(P.c/h)*(w-y) := by
    rw [coordT,coordT,← mul_sub,sub_sub_sub_cancel_right,
      abs_of_neg (mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hy))]
    ring
  simp only [smoothLap,Q,width,ha,P.coord_sq hh]
  have hs := Real.sq_sqrt (show 0 ≤ P.c/h by positivity)
  field_simp
  ring_nf
  rw [div_eq_mul_inv] at hs
  rw [hs]
  field_simp
  ring
#print axioms lap_lt
end Gen.Par
