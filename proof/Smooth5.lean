import Noise5
open CertSign Real MeasureTheory Set SHEUnified.R1 Filter
open scoped Topology ContDiff
noncomputable section
namespace Gen.Par
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
variable (P : Gen.Par) {z v : ℝ} {b : ℝ → ℝ}

open Unified.Theory08
variable (A : Suite)

theorem sharp1 (hb : ContDiff ℝ ∞ b) : ContDiffOn ℝ 1 (P.sharp b) (Ioi 0) := by
  apply (contDiffOn_succ_iff_deriv_of_isOpen (n := 0) isOpen_Ioi).mpr
  refine ⟨fun x hx => (P.sharp_diff hb hx).differentiableAt.differentiableWithinAt,by simp,?_⟩
  rw [contDiffOn_zero]
  apply ContinuousOn.congr (f := fun x => P.d/x * P.sharp (D b) x)
  · exact (continuousOn_const.div continuousOn_id (fun x hx => (mem_Ioi.mp hx).ne')).mul
      ((P.sharp_cont (one (Ds hb))).mono Ioi_subset_Ici_self)
  exact fun x hx => (P.sharp_diff hb hx).deriv

theorem sharp2 (hb : ContDiff ℝ ∞ b) : ContDiffOn ℝ 2 (P.sharp b) (Ioi 0) := by
  apply (contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioi).mpr
  refine ⟨fun x hx => (P.sharp_diff hb hx).differentiableAt.differentiableWithinAt,by simp,?_⟩
  apply ContDiffOn.congr (f := fun x => P.d/x * P.sharp (D b) x)
  · exact (contDiffOn_const.div contDiffOn_id (fun x hx => (mem_Ioi.mp hx).ne')).mul (P.sharp1 (Ds hb))
  exact fun x hx => (P.sharp_diff hb hx).deriv

theorem H2 (hb : ContDiff ℝ ∞ b) : ContDiffOn ℝ 2 (P.H b) (Ioi 0) := by
  apply (contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioi).mpr
  exact ⟨fun x hx => (P.H_diff hb hx).differentiableAt.differentiableWithinAt,by simp,
    (P.sharp1 hb).congr (fun x hx => (P.H_diff hb hx).deriv)⟩
theorem sharpδ (hb : ContDiff ℝ ∞ b) (hz : 0 < z) :
    δ (P.sharp b) z = P.d * P.sharp (D b) z := by
  rw [δ,(P.sharp_diff hb hz).deriv]
  field_simp
theorem sharpδδ (hb : ContDiff ℝ ∞ b) (hz : 0 < z) :
    δ (δ (P.sharp b)) z = P.d^2 * P.sharp (D (D b)) z := by
  have e : δ (P.sharp b) =ᶠ[𝓝 z] fun t => P.d * P.sharp (D b) t :=
    mem_of_superset (Ioi_mem_nhds hz) (fun _ hx => P.sharpδ hb hx)
  rw [δ,e.deriv_eq,((P.sharp_diff (Ds hb) hz).const_mul P.d).deriv]
  field_simp
#print axioms sharp2
#print axioms H2
#print axioms sharpδδ
end Gen.Par
