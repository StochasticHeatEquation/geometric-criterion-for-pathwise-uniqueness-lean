import Smooth5
open CertSign Real MeasureTheory Set SHEUnified.R1 Filter
open scoped Topology ContDiff
noncomputable section
namespace Gen.Par
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
variable (P : Gen.Par) {z v : ℝ} {b : ℝ → ℝ}

open Unified.Theory08
variable (A : Suite)

theorem smoothRelative (hz : 0 < z) (n : Measure ℝ) [IsProbabilityMeasure n] (t : ℝ) :
    ContDiffOn ℝ 2 (relative (P.test A) z n t) (Ici 0) := by
  have hp : ∀ x ∈ Ici (0:ℝ), 0 < 1+x := by
    intro x hx
    linarith [mem_Ici.mp hx]
  have hc : ContDiffOn ℝ 2 (fun x => C (update n t x)) (Ici 0) := by
    apply ContDiffOn.congr (f := fun x => (C n + 2 * x * f n t + x^2) / (1 + x)^2)
    · exact ContDiffOn.div (by fun_prop) (by fun_prop) (fun x hx => pow_ne_zero 2 (hp x hx).ne')
    exact fun x hx => C_update hx t
  have hg : ContDiffOn ℝ 2 (fun x => G (update n t x)) (Ici 0) := by
    apply ContDiffOn.congr (f := fun x => (G n + x * g t) / (1 + x))
    · exact ContDiffOn.div (by fun_prop) (by fun_prop) (fun x hx => (hp x hx).ne')
    exact fun x hx => G_update hx t
  have hr : ContDiffOn ℝ 2 (fun x => z*(1+x)) (Ici 0) := by fun_prop
  have hm : MapsTo (fun x => z*(1+x)) (Ici 0) (Ioi 0) := fun x hx => mul_pos hz (hp x hx)
  have hs := (P.sharp2 A.s).comp hr hm
  have hj := (P.sharp2 A.j).comp hr hm
  have hw := (P.sharp2 A.w).comp hr hm
  have hb := (P.H2 A.hB).comp hr hm
  exact (((((hr.mul hs).add ((hr.mul hj).mul hc)).add ((hr.mul hw).mul hg)).sub hb)).div_const z

theorem marks {a T : ℝ → ℝ} {m : Measure ℝ} {y : ℝ}
    (ha : ∀ r, 0 ≤ a r) (ht : Measurable T) (hz : 0 < ∫ r, a r ∂m) (hy : 0 < a y) :
    let z := ∫ r, a r ∂m
    let u := relative (P.test A) z (normalized a T m) (T y)
    (∀ α : Unified.Stable.Index, levy α (inserted (P.test A) a T m y) = z * (a y/z)^α.val * levy α u) ∧
    rightD (rightD (inserted (P.test A) a T m y)) 0 = a y ^ 2 / z * rightD (rightD u) 0 := by
  have := normalized_probability ha ht hz
  exact inserted_noise _ ha ht hz hy (P.smoothRelative A hz _ _)
#print axioms marks
end Gen.Par
