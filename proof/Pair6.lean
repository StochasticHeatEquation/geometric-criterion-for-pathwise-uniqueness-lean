import Moments6
open CertSign Real MeasureTheory Set SHEUnified.R1 Filter
open scoped Topology ContDiff
noncomputable section
namespace Gen.Par
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
variable (P : Gen.Par) {z v : ℝ} {b : ℝ → ℝ}

open Unified.Theory08
variable {h x : ℝ} {ρ : ℝ → ℝ}
def q1 (ρ : ℝ → ℝ) (x h : ℝ) := ∫ y, P.weight h x y ∂ac ρ
def q2 (ρ : ℝ → ℝ) (x h : ℝ) := ∫ y, P.weight h x y*g (P.coordT h x y) ∂ac ρ
def two (ρ : ℝ → ℝ) (x h : ℝ) (k : ℝ → ℝ → ℝ) :=
  ∫ y, P.weight h x y * (∫ w, P.weight h x w * k (P.coordT h x y) (P.coordT h x w) ∂ac ρ) ∂ac ρ
def q3 (ρ : ℝ → ℝ) (x h : ℝ) := P.two ρ x h Unified.Theory08.K
def width (t s : ℝ) := (119/100)*|t-s| * Unified.Theory08.K t s
theorem paired (hh : 0 < h) (hz : 0 < z) (he : P.q1 ρ x h = z)
    (k : ℝ → ℝ → ℝ) (hk : Measurable (Function.uncurry k)) :
    P.two ρ x h k = z^2 * ∫ t, ∫ s, k t s ∂P.law h x ρ ∂P.law h x ρ := by
  have := P.law_prob hh hz he
  have g (t : ℝ) : Measurable (k t) := hk.comp (measurable_const.prodMk measurable_id)
  have f : Measurable (fun t => ∫ s, k t s ∂P.law h x ρ) := (hk.stronglyMeasurable.integral_prod_right' (ν := P.law h x ρ)).measurable
  have e (t : ℝ) := moment (P.aw h x) (P.tw h x) (fun y => (P.wp hh x y).le) hz he (g t)
  have E := moment (P.aw h x) (P.tw h x) (fun y => (P.wp hh x y).le) hz he f
  unfold two
  simp_rw [e,mul_left_comm (P.weight h x _) z]
  unfold law at E ⊢
  rw [integral_const_mul,E]
  ring

theorem q_coords (hh : 0 < h) (hz : 0 < z) (he : P.q1 ρ x h = z) :
    P.q2 ρ x h = z*G (P.law h x ρ) ∧ P.q3 ρ x h = z^2*C (P.law h x ρ) ∧
    P.two ρ x h width = z^2 * ∫ t, ∫ s, width t s ∂P.law h x ρ ∂P.law h x ρ := by
  exact ⟨moment (P.aw h x) (P.tw h x) (fun y => (P.wp hh x y).le) hz he
    (b := g) (by unfold g;fun_prop),P.paired hh hz he Unified.Theory08.K
      (by unfold Function.uncurry Unified.Theory08.K;fun_prop),
    P.paired hh hz he width (by unfold Function.uncurry width Unified.Theory08.K;fun_prop)⟩
#print axioms q_coords
end Gen.Par
