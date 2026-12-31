import Time6
open CertSign Real MeasureTheory Set SHEUnified.R1 Filter
open scoped Topology ContDiff
noncomputable section
namespace Gen.Par
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
variable (P : Gen.Par) {z v : ℝ} {b : ℝ → ℝ}

open Unified.Theory08
variable {h : ℝ} {ρ : ℝ → ℝ}
theorem time1 (hh : 0 < h) [IsFiniteMeasure (ac ρ)] (x : ℝ) :
    HasDerivAt (P.q1 ρ x)
      (((-P.k-1/2)*P.q1 ρ x h+P.rawM ρ x h tm/(2*P.c))/h) h := by
  have e := P.timeBase (ρ := ρ) hh x (fun _ => 1) measurable_const (by simp)
    (-P.k-1/2) (1/(2*P.c)) (by
      intro y r hr
      simp only [mul_one]
      convert P.w_time hr x y using 1
      ring)
  unfold q1 rawM tm
  simpa only [rawM,mul_one,one_div,inv_mul_eq_div] using e
theorem time2 (hh : 0 < h) [IsFiniteMeasure (ac ρ)] (x : ℝ) :
    HasDerivAt (P.q2 ρ x)
      (((-P.k-1/2)*P.q2 ρ x h+(1+P.c)*P.rawM ρ x h tg/(2*P.c))/h) h := by
  have hg (t : ℝ) : |g t| ≤ 1 := by
    rw [g,abs_of_pos (exp_pos _),exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)
  have e := P.timeBase (ρ := ρ) hh x g (by unfold g;fun_prop) hg
    (-P.k-1/2) ((1+P.c)/(2*P.c)) (by
      intro y r hr
      convert P.singleTime hr x y using 1
      unfold tg
      ring)
  rw [div_mul_eq_mul_div] at e
  exact e
#print axioms time1
#print axioms time2
end Gen.Par
