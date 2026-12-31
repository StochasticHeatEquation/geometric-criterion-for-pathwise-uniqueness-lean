import Cusp7
open CertSign Real MeasureTheory Set SHEUnified.R1 Filter
open scoped Topology ContDiff
noncomputable section
namespace Gen.Par
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
variable (P : Gen.Par) {z v : ℝ} {b : ℝ → ℝ}

open Unified.Theory08
variable {h : ℝ} {ρ : ℝ → ℝ}
theorem lap_off (hh : 0 < h) (x : ℝ) {y w : ℝ} (hy : y ≠ w) :
    deriv (deriv (fun u => P.Q h x u w)) y + deriv (deriv (P.Q h x y)) w =
      P.smoothLap h x (y,w) := by
  rcases lt_or_gt_of_ne hy with g|g
  · exact P.lap_lt hh x g
  have e (t : ℝ) : (fun u => P.Q h x u t) = P.Q h x t := by
    funext u
    rw [Q,Q,K_symm,mul_comm (P.weight h x u)]
  have f : P.smoothLap h x (y,w) = P.smoothLap h x (w,y) := by
    simp only [smoothLap,width]
    rw [K_symm,abs_sub_comm,add_comm (P.coordT h x y ^ 2),mul_comm (P.weight h x y)]
  rw [e w,f,add_comm,← e y]
  exact P.lap_lt hh x g

def jump (h x y : ℝ) :=
  deriv (P.cutQ h x y (-(119/100*√(P.c/h)))) y -
    deriv (P.cutQ h x y (119/100*√(P.c/h))) y
theorem jump_eq (h x y : ℝ) : P.jump h x y = -2*(119/100)*√(P.c/h)*P.weight h x y^2 := by
  rw [jump,(P.cutD _ _ _ _ _).deriv,(P.cutD _ _ _ _ _).deriv]
  simp [cutQ,gaussY,cap,weight]
  ring
theorem diagonal (hh : 0 < h) (x : ℝ) (hz : 0 < P.q1 ρ x h) :
    (∫ y, 2*P.jump h x y*ρ y^2) =
      -(4*P.c*(119/100)/h)*P.q1 ρ x h ^ 2 * (∫ t, P.dens h x (P.q1 ρ x h) ρ t ^ 2) := by
  have hc := P.cp
  have e : (fun y => 2*P.jump h x y*ρ y^2) =
      fun y => (-4*(119/100)*√(P.c/h))*((P.weight h x y * ρ y)^2) := by
    funext y
    rw [P.jump_eq]
    ring
  rw [e,integral_const_mul,mul_assoc (-(4*P.c*(119/100)/h)),← P.diag hh hz x ρ]
  field_simp
  rw [Real.sq_sqrt (by positivity)]
  field_simp
def classical (h x : ℝ) (p : ℝ × ℝ) :=
  if p.1 = p.2 then P.smoothLap h x p else
    deriv (deriv (fun u => P.Q h x u p.2)) p.1 + deriv (deriv (P.Q h x p.1)) p.2
def totalLap (ρ : ℝ → ℝ) (x h : ℝ) :=
  (∫ p, P.classical h x p ∂(ac ρ).prod (ac ρ)) + ∫ y, 2*P.jump h x y*ρ y^2
theorem total_eq (hh : 0 < h) [IsFiniteMeasure (ac ρ)] (x : ℝ) (hz : 0 < P.q1 ρ x h) :
    P.totalLap ρ x h = P.lap3 ρ x h := by
  have e : P.classical h x = P.smoothLap h x := by
    funext p
    rw [classical]
    split
    · rfl
    · exact P.lap_off hh x ‹_›
  rw [← P.pairedLap hh x hz,pairLap,totalLap,e,P.diagonal hh x hz,neg_mul,neg_mul,sub_eq_add_neg]
#print axioms total_eq
end Gen.Par
