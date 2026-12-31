import Rel7
open CertSign Real MeasureTheory Set SHEUnified.R1 Filter
open scoped Topology ContDiff
noncomputable section
namespace Gen.Par
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
variable (P : Gen.Par) {z v : ℝ} {b : ℝ → ℝ}

open Unified.Theory08
variable (α : Unified.Stable.Index)

theorem jet1 (hz : 0 < z) (B : Polynomial ℝ) :
    δ (P.Tzero (P.sharp (ev B))) z = P.d * P.Tzero (P.sharp (D (ev B))) z := by
  have he : P.Tzero (P.sharp (ev B)) =ᶠ[𝓝 z] P.base (ev B) :=
    mem_of_superset (Ioi_mem_nhds hz) (fun _ ht => P.inversion B ht)
  rw [δ,he.deriv_eq]
  change δ (P.base (ev B)) z = _
  rw [P.baseδ (b := ev B) (polySmooth B) hz,D_ev,P.inversion _ hz]
theorem jet2 (hz : 0 < z) (B : Polynomial ℝ) :
    δ (δ (P.Tzero (P.sharp (ev B)))) z = P.d^2 * P.Tzero (P.sharp (D (D (ev B)))) z := by
  have he : δ (P.Tzero (P.sharp (ev B))) =ᶠ[𝓝 z] fun x =>
      P.d * P.base (D (ev B)) x := by
    filter_upwards [Ioi_mem_nhds hz] with x hx
    rw [P.jet1 hx,D_ev,P.inversion _ hx]
  have h := Ds (show ContDiff ℝ ∞ (ev B) from polySmooth B)
  have hd : DifferentiableAt ℝ (P.base (D (ev B))) z := by
    have g := (P.pulse_diff (h.differentiable (by simp)) hz 0).const_mul (Gamma P.p)
    unfold base
    simpa [base,pulse,shift,den,arg,mul_assoc] using g.differentiableAt
  rw [δ,he.deriv_eq,deriv_const_mul _ hd,mul_left_comm]
  change P.d * δ (P.base (D (ev B))) z = _
  rw [P.baseδ h hz,D_ev,D_ev,P.inversion _ hz]
  ring
theorem Tident (ha : α.val = P.α) : Unified.BetaInversion.T0 (α.val-1) = P.Tzero := by
  have h : P.α ≠ 2 := by rw [← ha];exact α.property.2.ne
  rw [Tzero,if_neg h,p,ha]
theorem primitive7 (hz : 0 < z) (ha : α.val = P.α) (B : Polynomial ℝ) (n : Measure ℝ) (t : ℝ) :
    levy α (relative (primitive (P.sharp (ev B))) z n t) =
      δ (P.Tzero (P.sharp (ev B))) z := by
  have h : ContDiff ℝ ∞ (ev B) := polySmooth B
  rw [(primitive_stable α hz (P.sharp2 h) (P.logs h) n t).2,P.jet1 hz B,← P.Tident α ha,
    shiftT α hz,← mul_div_assoc,← integral_const_mul]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  have hx0 := mem_Ioi.mp hx
  dsimp only
  rw [show delta = δ from rfl,P.sharpδ h (show 0 < z*(1+x) by positivity),ker]
  ring
#print axioms jet2
#print axioms primitive7
end Gen.Par
