import Pointwise7
import Drift5
open CertSign Real MeasureTheory Set SHEUnified.R1 Filter
open scoped Topology ContDiff
noncomputable section
namespace Gen.Par
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
variable (P : Gen.Par) {z v : ℝ} {b : ℝ → ℝ}

open Unified.Theory08
variable {h x : ℝ} {ρ : ℝ → ℝ}
def regular (ν : ℝ → ℝ) : Prop :=
  Measurable ν ∧ (∀ t, 0 ≤ ν t) ∧ IsProbabilityMeasure (ac ν) ∧
  Integrable (fun t => ν t^2) ∧ Integrable (fun t => t^2*ν t)
theorem moment2 (hh : 0 < h) (hz : 0 < z) (hr : Measurable ρ) (hp : ∀ y, 0 ≤ ρ y)
    (hi : Integrable ρ) (x : ℝ) :
    Integrable (fun t => t^2*P.dens h x z ρ t) := by
  have hc := P.cp
  have hm := P.dens_m h x z hr
  let c := P.cap h*(2*P.c)/z/√(P.c/h)
  have hj : Integrable (fun t => c*ρ (P.invT h x t)) :=
    ((hi.comp_add_right x).comp_div (by positivity)).const_mul c
  refine hj.mono' (by fun_prop) (Eventually.of_forall ?_)
  intro t
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg _) (P.dens_p hh hz hp x t))]
  have e : P.coordT h x (P.invT h x t) = t := by
    rw [coordT,invT,add_sub_cancel_right,mul_div_cancel₀ _ (by positivity)]
  have g := P.weighted_sq hh x (P.invT h x t)
  rw [e] at g
  unfold c dens
  convert mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right g hz.le) (sqrt_nonneg (P.c/h))) (hp (P.invT h x t)) using 1
  ring
theorem regular_law (hh : 0 < h) (hz : 0 < z) (hr : Measurable ρ) (hp : ∀ y, 0 ≤ ρ y)
    (hi : Integrable ρ) (hi2 : Integrable (fun y => ρ y ^ 2)) (he : P.q1 ρ x h = z) :
    regular (P.dens h x z ρ) := by
  have e := P.law_prob hh hz he
  rw [P.law_eq hh hz hr hp hi hi2 he] at e
  exact ⟨P.dens_m h x z hr,P.dens_p hh hz hp x,e,(P.dens_int hh hz hr hp hi hi2 x).2,
    P.moment2 hh hz hr hp hi x⟩

def pointDrift (A : Suite) (σ : ℝ) (ρ : ℝ → ℝ) (x h : ℝ) :=
  -h*deriv (P.Psi A ρ x) h + σ*P.Psi A ρ x h + h*P.Ls A ρ x h -
      h/2*deriv (deriv (fun y => P.H A.F (P.q1 ρ y h))) x
def ShapeSign (A : Suite) (σ : ℝ) :=
  ∀ ν, regular ν → ∀ v ∈ Ioc (0:ℝ) 1, P.shape A (stats (ac ν) (P.mu ν) ν) σ v ≤ 0
theorem regular_sign (s j w b f : Polynomial ℝ) (hj : j.eval 0 = 0)
    (σ : ℝ) (sign : P.ShapeSign (suiteOf s j w b f hj) σ)
    (hh : 0 < h) (hr : Measurable ρ) (hp : ∀ y, 0 ≤ ρ y)
    (hi : Integrable ρ) (hi2 : Integrable (fun y => ρ y ^ 2)) (hz : 0 < P.q1 ρ x h) :
    P.pointDrift (suiteOf s j w b f hj) σ ρ x h ≤ 0 := by
  apply P.pointwise_le s j w b f hj h x hh ρ hr hp hi hi2 hz σ
  rw [allStats,P.law_eq hh hz hr hp hi hi2 rfl]
  exact sign _ (P.regular_law hh hz hr hp hi hi2 rfl)
#print axioms regular_sign
end Gen.Par
