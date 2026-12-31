import Product6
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
theorem time3 (hh : 0 < h) [IsFiniteMeasure (ac ρ)] (x : ℝ) :
    HasDerivAt (P.q3 ρ x)
      (((-2*P.k-1)*P.q3 ρ x h+P.two ρ x h pairM/(2*P.c)+P.two ρ x h width/2)/h) h := by
  let μ := (ac ρ).prod (ac ρ)
  let a := -2*P.k-1
  let F := fun r => P.prodK x r κ
  let H := fun r p => (a*F r p+P.prodK x r pairM p/(2*P.c)+P.prodK x r width p/2)/r
  have hF (r : ℝ) : Measurable (F r) := P.prod_meas x r (k := κ)
    (by unfold Function.uncurry Unified.Theory08.K;fun_prop)
  have hm (r : ℝ) : Measurable (P.prodK x r pairM) :=
    P.prod_meas x r (by unfold Function.uncurry pairM Unified.Theory08.K;fun_prop)
  have hw (r : ℝ) : Measurable (P.prodK x r width) :=
    P.prod_meas x r (by unfold Function.uncurry width Unified.Theory08.K;fun_prop)
  have hK (t s : ℝ) : |κ t s| ≤ 1 := by rw [← Real.norm_eq_abs];exact K_bound t s
  have hf {r : ℝ} (hr : 0 < r) : Integrable (F r) μ :=
    (integrable_const (P.cap r^2)).mono' (hF r).aestronglyMeasurable (Eventually.of_forall
      (fun p => by rw [Real.norm_eq_abs];exact P.prod_bound hr x p hK))
  have hi : Integrable (P.prodK x h pairM) μ :=
    (integrable_const (P.cap h^2*(4*P.c))).mono' (hm h).aestronglyMeasurable (Eventually.of_forall
      (fun p => by rw [Real.norm_eq_abs];exact P.prod_m_bound hh x p))
  have hj : Integrable (P.prodK x h width) μ :=
    (integrable_const (P.cap h^2)).mono' (hw h).aestronglyMeasurable (Eventually.of_forall
      (fun p => by rw [Real.norm_eq_abs];exact P.prod_bound hh x p width_le))
  have hc := P.cp
  have hp : 0 < h/2 := by positivity
  let M := P.cap (h/2)^2
  have hd : HasDerivAt (fun r => ∫ p, F r p ∂μ) (∫ p, H h p ∂μ) h := by
    refine under μ (Ioi_mem_nhds (show h/2<h by linarith)) F H hF (by unfold H;fun_prop)
      (P.cap h^2) ((|a| * M+M*(4*P.c)/(2*P.c)+M/2)/(h/2))
      (fun p => P.prod_bound hh x p hK) ?_ ?_
    · intro p r hr
      have hr' := hp.trans (mem_Ioi.mp hr)
      have e : P.cap r ^ 2 ≤ M := pow_le_pow_left₀ (P.cap_p hr').le (P.cap_le hh hr) 2
      unfold H
      rw [abs_div,abs_of_pos hr']
      refine (div_le_div_of_nonneg_left (abs_nonneg _) hp (mem_Ioi.mp hr).le).trans
        (div_le_div_of_nonneg_right ?_ hp.le)
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
      · rw [abs_mul];exact mul_le_mul_of_nonneg_left ((P.prod_bound hr' x p hK).trans e) (abs_nonneg _)
      · rw [abs_div,abs_of_pos (by positivity : 0<2*P.c)]
        exact div_le_div_of_nonneg_right ((P.prod_m_bound hr' x p).trans
          (mul_le_mul_of_nonneg_right e (by positivity))) (by positivity)
      · rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
        exact div_le_div_of_nonneg_right ((P.prod_bound hr' x p width_le).trans e) (by norm_num)
    intro p r hr
    convert P.pairTime (hp.trans hr) x p.1 p.2 using 1
    · rfl
    unfold H F prodK a
    ring
  have e : (∫ p, H h p ∂μ) = ((-2*P.k-1)*P.q3 ρ x h+P.two ρ x h pairM/(2*P.c)+
      P.two ρ x h width/2)/h := by
    have i : Integrable (fun p => a*F h p+P.prodK x h pairM p/(2*P.c)) μ :=
      ((hf hh).const_mul a).add (hi.div_const _)
    unfold H
    rw [integral_div,integral_add i (hj.div_const _),integral_add ((hf hh).const_mul a)
      (hi.div_const _), integral_const_mul,integral_div,integral_div]
    unfold F μ
    rw [P.prod_eq x h κ (hf hh),P.prod_eq x h pairM hi,P.prod_eq x h width hj]
    rfl
  rw [← e]
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hh] with r hr
  exact (P.prod_eq x r κ (hf hr)).symm
#print axioms time3
end Gen.Par
