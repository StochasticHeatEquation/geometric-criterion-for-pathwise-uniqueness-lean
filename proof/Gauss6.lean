import Physical6
open CertSign Real MeasureTheory Set SHEUnified.R1 Filter
open scoped Topology ContDiff
noncomputable section
namespace Gen.Par
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
variable (P : Gen.Par) {z v : ℝ} {b : ℝ → ℝ}

open Unified.Theory08
variable (A : Suite)
theorem right2 {u v w l : ℝ → ℝ}
    (a : ContDiffOn ℝ 2 u (Ici 0)) (b : ContDiffOn ℝ 2 v (Ici 0))
    (c : ContDiffOn ℝ 2 w (Ici 0)) (d : ContDiffOn ℝ 2 l (Ici 0)) :
    rightD (rightD (u+v+w-l)) 0 =
      rightD (rightD u) 0 + rightD (rightD v) 0 + rightD (rightD w) 0 - rightD (rightD l) 0 := by
  have e : EqOn (rightD (u+v+w-l)) (rightD u + rightD v + rightD w - rightD l) (Ici 0) :=
    fun x hx => sumD (a.differentiableOn (by simp) x hx) (b.differentiableOn (by simp) x hx)
      (c.differentiableOn (by simp) x hx) (d.differentiableOn (by simp) x hx)
  have h {u : ℝ → ℝ} (a : ContDiffOn ℝ 2 u (Ici 0)) : DifferentiableWithinAt ℝ (rightD u) (Ici 0) 0 :=
    ((contDiffOn_succ_iff_derivWithin (n := 1) (uniqueDiffOn_Ici 0)).mp a).2.2.differentiableOn
      (by simp) _ self_mem_Ici
  rw [rightD_congr e self_mem_Ici,sumD (h a) (h b) (h c) (h d)]
theorem nearD (hb : ContDiff ℝ ∞ b) (hz : 0 < z) :
    ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ (P.sharp b) y :=
  mem_of_superset (Ioi_mem_nhds hz) (fun x hx => (P.sharp_diff hb hx).differentiableAt)
theorem atomicG (hz : 0 < z) (n : Measure ℝ) [IsFiniteMeasure n] (t : ℝ) :
    rightD (rightD (relative (P.test A) z n t)) 0 =
      (delta2 (P.sharp A.S) z + delta (P.sharp A.S) z - delta (P.sharp A.B) z +
       C n * (2*P.sharp A.J z - 3*delta (P.sharp A.J) z + delta2 (P.sharp A.J) z)
       + 2 * P.sharp A.J z + G n * (delta2 (P.sharp A.W) z - delta (P.sharp A.W) z)) +
      (4*(delta (P.sharp A.J) z-P.sharp A.J z))*f n t + (2*delta (P.sharp A.W) z)*g t := by
  obtain ⟨s,j,w,b⟩ := P.rel_diff A hz n t
  have hc := (P.sharp2 A.hB).continuousOn
  have hp := primitive_gaussian (n := n) (Measure.dirac t) hz
    ((P.logs A.hB).interval hc) hc (P.sharp_diff A.hB hz).differentiableAt
  simp [Unified.Theory08.gaussian] at hp
  rw [P.rel_sum,right2 s j w b,hp,
    (mass_profile (n := n) hz t).second (P.nearD A.s hz) (P.sharp_dd A.s hz),
    (pair_profile (n := n) hz t).second (P.nearD A.j hz) (P.sharp_dd A.j hz),
    (single_profile (n := n) hz t).second (P.nearD A.w hz) (P.sharp_dd A.w hz)]
  ring
#print axioms atomicG
end Gen.Par
