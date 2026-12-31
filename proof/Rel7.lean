import Boundary7
open CertSign Real MeasureTheory Set SHEUnified.R1 Filter
open scoped Topology ContDiff
noncomputable section
namespace Gen.Par
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
variable (P : Gen.Par) {z v : ℝ} {b : ℝ → ℝ}

open Unified.Theory08
variable (α : Unified.Stable.Index)

theorem reduced (hz : 0 < z) (hb : ContDiff ℝ ∞ b) (a c e : ℝ) (u : ℝ → ℝ)
    (h : StableFormula α (P.sharp b) z a c e u) :
    levy α u =
      a*P.d^2*Unified.BetaInversion.T0 (α.val-1) (P.sharp (D (D b))) z +
      (α.val*c-(α.val-1)*a)*P.d*Unified.BetaInversion.T0 (α.val-1) (P.sharp (D b)) z +
      e*α.val*(α.val-1)*Unified.BetaInversion.T0 (α.val-1) (P.sharp b) z := by
  have i := (P.Kint α hz (Ds (Ds hb))).integrable.const_mul (a*P.d^2)
  have j := (P.Kint α hz (Ds hb)).integrable.const_mul ((α.val*c-(α.val-1)*a)*P.d)
  have k := (P.Kint α hz hb).integrable.const_mul (e*α.val*(α.val-1))
  have hk : IntegrableOn (P.mainK α b z a c e) (Ioi 0) := (i.add j).add k
  obtain ⟨hc,h0⟩ := P.auxZero α hz hb a c e
  have ht := P.auxTop α hz hb a c e
  have hd : ∀ x ∈ Ioi (0:ℝ), HasDerivAt (P.aux α b z a c e)
      ((transformed α (P.sharp b) z a c e - P.mainK α b z a c e) x) x :=
    fun _ hx => P.auxD α hz hb a c e hx
  have w := integral_Ioi_of_hasDerivAt_of_tendsto hc.continuousWithinAt hd
    (h.2.1.integrable.sub hk.integrable) ht
  rw [integral_sub' h.2.1.integrable hk.integrable,h0,sub_zero] at w
  rw [h.2.2,sub_eq_zero.mp w]
  have he : P.mainK α b z a c e = (fun x => a*P.d^2*ker α z (P.sharp (D (D b))) x) +
      (fun x => (α.val*c-(α.val-1)*a)*P.d*ker α z (P.sharp (D b)) x) +
      (fun x => e*α.val*(α.val-1)*ker α z (P.sharp b) x) := rfl
  rw [he,integral_add' (i.add j) k,integral_add' i j,integral_const_mul,integral_const_mul,
    integral_const_mul,shiftT α hz,shiftT α hz,shiftT α hz]
  ring
#print axioms reduced
end Gen.Par
