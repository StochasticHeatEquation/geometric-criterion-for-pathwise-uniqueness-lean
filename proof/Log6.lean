import Scale5
import Unified.Theory08.PrimitiveStable
open CertSign Real MeasureTheory Set SHEUnified.R1 Filter
open scoped Topology ContDiff
noncomputable section
namespace Gen.Par
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
variable (P : Gen.Par) {z v : ℝ} {b : ℝ → ℝ}

open Unified.Theory08
theorem sharp_dd (hb : ContDiff ℝ ∞ b) (hz : 0 < z) :
    DifferentiableAt ℝ (deriv (P.sharp b)) z := by
  have h := ((contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioi).mp (P.sharp2 hb)).2.2
  exact (h.differentiableOn (by simp) _ hz).differentiableAt (Ioi_mem_nhds hz)
theorem sharpBound (hb : ContDiff ℝ ∞ b) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x > 0, |P.sharp b x| ≤ M := by
  obtain ⟨M,hM,h⟩ := compact_bound (P.contR (one hb))
  refine ⟨M,hM,fun x hx => ?_⟩
  rw [sharp,abs_mul,abs_of_nonneg (P.om hx.le).1]
  exact (mul_le_of_le_one_left (abs_nonneg _) (P.om hx.le).2).trans (h _ (P.vr hx.le))
theorem logs (hb : ContDiff ℝ ∞ b) : LogBounds (P.sharp b) := by
  obtain ⟨a,ha,ha'⟩ := P.sharpBound hb
  obtain ⟨c,hc,hc'⟩ := P.sharpBound (Ds hb)
  obtain ⟨e,he,he'⟩ := P.sharpBound (Ds (Ds hb))
  have hd := P.dp
  refine ⟨a+P.d*c+P.d^2*e,fun x hx => ?_⟩
  rw [← delta_twice (P.sharp_dd hb hx)]
  change |P.sharp b x| ≤ _ ∧ |δ (P.sharp b) x| ≤ _ ∧ |δ (δ (P.sharp b)) x| ≤ _
  rw [P.sharpδ hb hx,P.sharpδδ hb hx,abs_mul,abs_mul,abs_of_pos hd,abs_of_nonneg (sq_nonneg P.d)]
  have hc0 := mul_nonneg hd.le hc
  have he0 := mul_nonneg (sq_nonneg P.d) he
  exact ⟨by linarith [ha' x hx],by linarith [mul_le_mul_of_nonneg_left (hc' x hx) hd.le],
    by linarith [mul_le_mul_of_nonneg_left (he' x hx) (sq_nonneg P.d)]⟩
#print axioms logs
end Gen.Par
